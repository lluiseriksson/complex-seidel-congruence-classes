import Lake
open Lake DSL

package «complex_seidel_congruences» where
  leanOptions := #[
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib «ComplexSeidelCongruences» where
  roots := #[
    `ComplexSeidelCongruences.CongruenceExponents,
    `ComplexSeidelCongruences.FrobeniusAlgebra,
    `ComplexSeidelCongruences.GadgetValuations,
    `ComplexSeidelCongruences.EquiangularAndTraceCerts
  ]

lean_lib «AuditAxioms» where
  roots := #[`AuditAxioms]
