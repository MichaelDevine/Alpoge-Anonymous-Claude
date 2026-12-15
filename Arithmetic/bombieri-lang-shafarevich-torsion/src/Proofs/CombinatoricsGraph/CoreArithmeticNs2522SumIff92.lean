import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsEqPart6
import Proofs.WittSubspace.CoreArithmeticNs2522LogHeightExists

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Module Height

variable {g M H k : ℕ} {Λ Λ' h_step_hyp_26960 : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ}

open Polynomial in
theorem sum_iff_lem_92 (R : List (List ℤ)) : ∃ Z : Finset ℂ, Z.card ≤ (R.map List.length).sum ∧
    ∀ x : ℂ, ∀ l ∈ R, (∃ a ∈ l, a ≠ 0) → l.foldr (fun (a : ℤ) s => a + x * s) 0 = 0 → x ∈ Z := by
  classical
  have one (l : List ℤ) : ∃ P : ℂ[X], P.natDegree ≤ l.length ∧ (P = 0 → ∀ a ∈ l, a = 0) ∧
      ∀ x, P.eval x = l.foldr (fun (a : ℤ) s => a + x * s) 0 := by
    induction l with
    | nil => exact ⟨0, le_rfl, by simp, by simp⟩
    | cons a l ih =>
      obtain ⟨P, d, z, e⟩ := ih
      refine ⟨C (a : ℂ) + X * P, ?_, fun o => ?_, fun x => by simp [e]⟩
      · rw [natDegree_C_add, List.length_cons, add_comm]
        exact natDegree_mul_le.trans (add_le_add natDegree_X_le d)
      · obtain rfl : a = 0 := by simpa using congrArg (eval 0) o
        exact List.forall_mem_cons.2 ⟨rfl, z (by simpa using o)⟩
  induction R with
  | nil => exact ⟨∅, le_rfl, by simp⟩
  | cons l R ih =>
    obtain ⟨Z, c, m⟩ := ih
    obtain ⟨P, d, z, e⟩ := one l
    refine ⟨P.roots.toFinset ∪ Z, (Finset.card_union_le _ _).trans (add_le_add
      ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans d)) c), fun x => List.forall_mem_cons.2
        ⟨fun ⟨a, h, o⟩ r => ?_, fun l h o r => Finset.mem_union_right _ (m x l h o r)⟩⟩
    exact Finset.mem_union_left _ (Multiset.mem_toFinset.2 ((mem_roots fun q => o (z q a h)).2 ((e x).trans r)))

theorem finrank_matrix_card_exists_lem_2 (M₀ : M ≠ 0) (h_dvd_hyp_98 : 8 ∣ M) (level : polynomialRingsDef_776 g ∣ M) (H : ℕ) :
    ∃ S : Finset (Matrix (Fin g) (Fin g) ℂ), S.card ≤ ((IsWittSubspaceLePred60 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map
      List.length).sum ^ (M ^ g * M ^ g * (M ^ g * M ^ g)) ∧ ∀ (L : Type) [Field L] [NumberField L]
      (z : WittSubspaceNs800 g M L), finrank ℚ L ≤ H → mulHeight z.y ≤ H → ∃ Ω ∈ S, IsPolynomialRingsIffPred28 (matrixMatrixDef_12 z.Ω) (matrixMatrixDef_12 Ω) := by
  classical
  obtain ⟨Z, c, m⟩ := sum_iff_lem_92 (IsWittSubspaceLePred60 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  let code (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // MatrixLinearNs1282 Ω}) (b : MatrixLinearNs1568 (Fin g) M × MatrixLinearNs1568 (Fin g) M) :=
    matrixMatrixDef_44 M Ω.1 b.1 / matrixMatrixDef_44 M Ω.1 b.2
  refine ⟨(Fintype.piFinset fun _ => Z).image fun x => if h : ∃ Ω, code Ω = x then h.choose.1 else 0,
    Finset.card_image_le.trans ?_, fun L _ _ z hd hy => ?_⟩
  · simpa using Nat.pow_le_pow_left c _
  have h : ∃ Ω, code Ω = code ⟨_, z.absDef_314⟩ := ⟨_, rfl⟩
  refine ⟨h.choose.1, Finset.mem_image.2 ⟨_, Fintype.mem_piFinset.2 fun b => ?_, dif_pos h⟩, ?_⟩
  · obtain ⟨κ, inf_place_fld_8, e⟩ := z.core_arithmetic_prop_of_matrix_lem_110
    obtain ⟨l, a, o, r⟩ := witt_subspace_exists_of_finrank_lem_2 z.i hd ((matrix_le_lem_192 z.y b.1 b.2).trans hy)
    refine m _ l a o ?_
    simpa only [code, e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ inf_place_fld_8, Function.comp_apply] using r
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 z.absDef_314 (even_iff_two_dvd.2 (.trans (by decide) h_dvd_hyp_98)) M₀ 0)
  replace hb : matrixMatrixDef_44 M z.Ω b ≠ 0 := fun q => hb (by
    rw [witt_subspace_ne_zero_lem_248 z.absDef_314, mvpoly_poly_eq_lem_4, zero_add, show CoreArithmeticNs1748 _ _ = 0 from q, mul_zero, Pi.zero_apply])
  refine polynomial_rings_prop_lem_1320 z M₀ level h.choose.2 (κ := matrixMatrixDef_44 M z.Ω b / matrixMatrixDef_44 M h.choose.1 b) (funext fun a => ?_)
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun h.choose_spec (a, b),
    div_mul_cancel₀ _ hb]

theorem card_le_of_matrix_lem_8 (k₀ : k ≠ 0) (Ω : Matrix (Fin g) (Fin g) ℂ) : ∃ S : Finset (AddSubgroup (Fin g → ℂ)),
    S.card ≤ 2 ^ k ^ (g + g) ∧ ∀ Λ ≤ matrixMatrixDef_12 Ω, (∀ z ∈ matrixMatrixDef_12 Ω, k • z ∈ Λ) → Λ ∈ S := by
  classical
  have := NeZero.mk k₀
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin g ⊕ Fin g → ℤ) →+ Fin g → ℂ, matrixMatrixDef_12 Ω = φ.range := ⟨_, rfl⟩
  rw [hφ]
  let r (m : Fin g ⊕ Fin g → ℤ) (j) : ZMod k := m j
  refine ⟨Finset.univ.image fun T : Set _ => .closure (φ '' (r ⁻¹' T)), Finset.card_image_le.trans (by simp),
    fun Λ le h => Finset.mem_image.2 ⟨r '' (φ ⁻¹' Λ), Finset.mem_univ _, le_antisymm ?_ fun v core_arithmetic_eq_lem_15176 => ?_⟩⟩
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨m, ⟨m', a, e⟩, rfl⟩
    choose q hq using fun j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun e j)
    rw [show m = m' + k • q from funext fun j => by simp [← hq], map_add, map_nsmul]
    exact add_mem a (h _ ⟨q, rfl⟩)
  · obtain ⟨m, rfl⟩ := le core_arithmetic_eq_lem_15176
    exact AddSubgroup.subset_closure ⟨m, ⟨m, core_arithmetic_eq_lem_15176, rfl⟩, rfl⟩

theorem combinatorics_graph_prop_of_computable_lem_14 {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (p : IsComputableExistsPred118) (hM : Computable M) (hC : Computable₂ C)
    (h : IsWittSubspaceNeZeroPred26 M C) (level : ∀ g, polynomialRingsDef_776 g ∣ M g) : IsComputableCardExistsPred := by
  classical
  obtain ⟨H, hH, k⟩ := discr_finrank_le_of_computable_lem p hM hC h
  obtain ⟨W, hW, e⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((IsWittSubspaceLePred60 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, ArtinGaloisNs790.LinearRecurrenceNatNs8.computable_eq_lem_1308 (ArtinGaloisNs790.LinearRecurrenceNatNs8.map computable_eq_lem_1242 (ArtinGaloisNs790.LinearRecurrenceNatNs8.computable_eq_lem_26 .snd)), fun _ => rfl⟩
  have hB : Computable fun x : ℕ × ℕ => W (3 ^ H x.1) ^ (M x.2 ^ x.2 * M x.2 ^ x.2 * (M x.2 ^ x.2 * M x.2 ^ x.2)) *
      2 ^ x.1.factorial ^ (x.2 + x.2) := by fun_prop
  refine ⟨_, ArtinGaloisNs790.LinearRecurrenceNatNs8.computable_eq_lem_1308 (ArtinGaloisNs790.LinearRecurrenceNatNs8.map (h := fun n g => W (3 ^ H n) ^ (M g ^ g * M g ^ g * (M g ^ g * M g ^ g)) *
    2 ^ n.factorial ^ (g + g)) (ArtinGaloisNs790.LinearRecurrenceNatNs8.computable_eq_lem_14 .succ) hB), fun n g hg => ?_⟩
  obtain ⟨S, c, m⟩ := finrank_matrix_card_exists_lem_2 (h g).1 (h g).2.1 (level g) (3 ^ H n)
  choose T c' m' using card_le_of_matrix_lem_8 (g := g) n.factorial_ne_zero
  refine ⟨S.biUnion T, (Finset.card_biUnion_le_card_mul _ _ _ fun Ω _ => c' Ω).trans
    ((Nat.mul_le_mul_right _ (e _ ▸ c)).trans (sum_le_lem_488 (fun g => W (3 ^ H n) ^ (M g ^ g * M g ^ g *
      (M g ^ g * M g ^ g)) * 2 ^ n.factorial ^ (g + g)) hg)), ?_⟩
  rintro _ ⟨K, _, A, σ, U, t, u, Ω, N, rfl, hK, good, x, s, d, a, b, rfl⟩
  obtain ⟨L, _, z, rfl, deg, ht⟩ := k n K A σ U t u Ω N hK hg good x s d
    (fun v q => (a v q).imp fun _ => Eq.symm) fun v => b _ ⟨v, rfl⟩
  obtain ⟨Ω, mem, φ, hφ⟩ := m L z (deg.trans (Nat.lt_pow_self (by decide)).le) (log_height_finrank_ne_zero_lem_10 ht)
  let ψ := φ.symm.trans (N.toLinearEquiv' (N.invertibleOfIsUnitDet d.isUnit))
  refine ⟨u.ker.comap ψ.toLinearMap.toAddMonoidHom, Finset.mem_biUnion.2 ⟨Ω, mem, m' _ _ (fun v q => ?_)
    fun v q => ?_⟩, ψ.symm, fun v => iff_of_eq (congrArg (· ∈ u.ker) (ψ.apply_symm_apply v))⟩
  · exact φ.apply_symm_apply v ▸ (hφ _).2 (a _ q)
  · rw [AddSubgroup.mem_comap, map_nsmul, AddMonoidHom.mem_ker, map_nsmul]
    exact b _ ((hφ _).1 ((φ.apply_symm_apply v).symm ▸ q))

end CoreArithmeticNs2522
