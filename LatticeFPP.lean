module

public import LatticeFPP.Variance

@[expose] public section

/-!
# Fluctuations for iid first-passage percolation on the lattice

The main statements for independent uniform edge weights on [1,2] are
`LatticeFPP.uniform_lattice_power` and `LatticeFPP.uniform_lattice_fluctuations`.
The nonexistence of a finite dimension threshold is formalized as
`LatticeFPP.no_upper_critical_dimension`. Also included are arbitrary-radius
estimates (`LatticeFPP.uniform_lattice_widths`) and a variance lower bound
(`LatticeFPP.uniform_lattice_variance`).
-/
