import Proofs.ArtinGalois.ArtinGaloisNs858AbsExists

namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs858

theorem core_arithmetic_eq_lem_13798 (h : CoreArithmeticStruct386) : Plane := by
  intro K L _ _ _ _ _ _ W hW f m Q ν b hb hr hN
  have := val_iff_lem_12 L h hW
  obtain ⟨z, a, G, p, c⟩ := artin_galois_exists_lem_514 ν hb hr hN
  exact ⟨⟨f, z, G, p, none⟩, rfl, ⟨c.mem, c.artin_galois_le_lem_868, fun _ e => log_height_finrank_log_le_lem ν.tr (artin_galois_eq_lem_3492 b) (c.artin_galois_mem_lem_880 ν.tr e)⟩,
    c.eqn.monic, c.eqn.degree, (c.eqn.ker G).2 dvd_rfl, c.eqn.top,
    fun i j => ⟨coeff_iff_lem_42.1 c.eqn.mem i j, coeff_iff_lem_42.1 c.hmem i j⟩, c.matrix_linear_ne_zero_of_matrix_lem_2⟩

end Arithmetic2.CoreArithmeticNs50
