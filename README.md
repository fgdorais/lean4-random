# Batteries Cell Template

A template for creating a Batteries cell: an independent Lean 4 repository that can be safely
imported together with [Batteries](https://github.com/leanprover-community/batteries). Cells are
kept up to date with Batteries and compatible with each other by the Batteries maintainers. See
the "Batteries Cell Network" section of the Batteries README for the current list of cells.

## Creating a cell

1. Click "Use this template" and turn on the "Include all branches" option, so that the new
   repository gets both the `main` and `nightly-testing` branches. It also gets a copy of the
   template's `cell-info` branch, which the first CD Pipeline run on each branch overwrites.

2. [Create a fine-grained personal access token][pat] with access to the new repository and with
   read and write permissions for contents, pull requests and workflows. Save it as a repository
   secret named `BATTERIES_CELL_TOKEN`. The workflows push and open pull requests with this
   token; pushes made with the default `GITHUB_TOKEN` would not trigger the CI and CD workflows.

3. Rename the package and library on both branches:
   - in `lakefile.toml`, replace the package name `batteries-cell-test` and the library
     `BatteriesCell` with your own names, and update `defaultTargets` to match;
   - rename `BatteriesCell.lean` to the new library's root module.

   Keep the `batteries` requirement as it is on each branch: Batteries `main` on `main`, and the
   copy of Batteries in [leanprover/downstream-lean4][downstream] on `nightly-testing`:

   ```toml
   [[require]]
   name = "batteries"
   git = "https://github.com/leanprover/downstream-lean4"
   rev = "green"
   subDir = "batteries"
   ```

   For a [half-cell](#half-cells), remove the `batteries` requirement from `lakefile.toml` on
   both branches instead, and the `import Batteries` from the root module.

4. Replace this README with one describing your cell, including how to require it:

   ```toml
   [[require]]
   name = "your-cell"
   git = "https://github.com/your-org/your-cell"
   rev = "main"
   ```

5. Register the cell with the [cell monitor][monitor] by opening a pull request that adds an
   entry for it to [`cells.toml`][cells-toml] there:

   ```toml
   [[cell]]
   repo = "your-org/your-cell"
   ```

Keep the GitHub workflows as they are: they are what keeps the cell in step with Batteries and
what the cell monitor reads.

## Half-cells

A half-cell is a cell that doesn't require Batteries, such as a library with no use for it or
one that Batteries itself might someday require. It is set up and run exactly like any other
cell, with the same branches, workflows and registration with the cell monitor, and its
toolchains still follow Batteries: Batteries `main` on `main`, and the `green` branch of
downstream-lean4 on `nightly-testing`. That keeps every cell on the same toolchain, so a cell
that requires a half-cell together with Batteries can always build. A half-cell that followed
the newest Lean nightly instead could use names that the `green` toolchain doesn't have yet,
and break the `nightly-testing` branch of every cell that requires it.

A half-cell becomes a full cell by adding the `batteries` requirement. Since it doesn't import
Batteries, its own build can't catch a declaration that clashes with one in Batteries: that
only shows up in a cell that imports both. Its requirements on other packages should be
half-cells too, or follow the same toolchains.

## Branches and workflows

The `main` branch builds against Batteries `main` and its Lean toolchain. The `nightly-testing`
branch builds against the copy of Batteries in [leanprover/downstream-lean4][downstream], at its
`green` branch, and the Lean nightly toolchain of that branch. A half-cell takes only the
toolchains. Requirements on other cells use their `nightly-testing` branches.

- **CI Pipeline** (`ci-pipeline.yml`) builds every pull request to `main` or `nightly-testing`.
- **CD Pipeline** (`cd-pipeline.yml`) builds every push to `main` or `nightly-testing`. After a
  successful build on `main`, it merges `main` into `nightly-testing`, keeping the
  `lean-toolchain` and `lake-manifest.json` of `nightly-testing`. It takes the `lakefile.toml` of
  `main`, but keeps the source (`git`, `rev` and `subDir`) of each requirement of
  `nightly-testing`. After every successful build, it also publishes the cell's info for the
  [cell monitor](#cell-monitor) to the `cell-info` branch.
- **Update Nightly Toolchain** (`update-nightly-testing-toolchain.yml`) runs daily. When the
  toolchain of the `green` branch of downstream-lean4 changes, or when a requirement's branch has
  moved past the revision in the manifest, it updates the toolchain and manifest of
  `nightly-testing` and pushes the result.
- **Update Main Toolchain** (`update-main-toolchain.yml`) runs daily. When the toolchain of
  Batteries `main` changes, it merges `nightly-testing` into a new branch, sets the toolchain to
  match Batteries `main`, keeps the `main` lakefile, and opens a pull request to `main`. Changes
  needed to adapt to a new toolchain can therefore be made on `nightly-testing` ahead of time.
  When only a requirement's branch has moved, it opens a pull request that updates the manifest.
  The CI Pipeline merges these pull requests once they build.

Neither update workflow ever moves the toolchain down, and the CI Pipeline fails any pull request
that would.
- **Build** (`build.yml`) is the shared build job, run with `--wfail` so that warnings fail the
  build. Every default target is built, so include your test library in `defaultTargets` if you
  want CI to run your tests.

All workflows can also be started by hand from the Actions tab.

## Cell monitor

The [cell monitor][monitor] checks every few hours that the cells registered in its
[`cells.toml`][cells-toml] are up to date and can be used together, without building any of
them. Its README shows the current status of each cell on `main` and on `nightly-testing`. On
each branch, a cell should:

- be on the expected toolchain: that of Batteries `main` for `main`, and that of the `green`
  branch of downstream-lean4 for `nightly-testing`;
- have a successful CD Pipeline run at the head of the branch;
- pin each requirement at the current head of the branch it tracks;
- agree with the other cells on the revision of every package they share;
- not define a module or a public declaration that another cell also defines. Two cells may both
  have a theorem of the same name if its statement is the same, since Lean accepts that on import.

The monitor gets this from what the cell publishes: its `lean-toolchain`, its
`lake-manifest.json`, its CD Pipeline runs, and the files on its `cell-info` branch. After each
successful build, the `publish-cell-info` job of the CD Pipeline runs
[`.github/cell_info.lean`](.github/cell_info.lean) on the cell's own modules and pushes two
files for the branch to `cell-info`:

- `<branch>.json`: the commit, the CD run, the toolchain, the manifest packages and the list of
  modules;
- `<branch>.decls.txt`: the public declarations, one per line, with a hash of the statement of
  each theorem.

This job never fails the CD Pipeline. If it can't publish, the previous files stay in place and
the monitor reports them as out of date. Don't delete or protect the `cell-info` branch, and
don't edit it by hand.

Usually nothing needs to be done when the monitor reports a problem, because the update
workflows fix a stale toolchain or requirement within a day. A failed CD Pipeline run or a clash
with another cell needs a fix in the cell.

[cells-toml]: https://github.com/fgdorais/batteries-cell-monitor/blob/main/cells.toml
[downstream]: https://github.com/leanprover/downstream-lean4
[monitor]: https://github.com/fgdorais/batteries-cell-monitor
[pat]: https://docs.github.com/en/authentication/keeping-your-account-and-data-secure/managing-your-personal-access-tokens#creating-a-fine-grained-personal-access-token
