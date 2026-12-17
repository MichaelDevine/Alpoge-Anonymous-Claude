import Proofs.IntermediateField.IntermediateFieldPadicMatrixEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe66
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26
import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs2111.G
open Matrix Complex Polynomial Finset aux_sym_6671.L aux_sym_6671.AuxNs5964
open aux_sym_7836 (AuxNs5604 aux_sym_3395 Eqv)
open aux_sym_4504 (AuxNs6081 AuxNs742)
open AuxNs6498 (aux_decl_38)
open Top (aux_sym_6424)

def primeDef_170 (S : aux_sym_10109) : Prop := ∀ D, Top.auxDef_13952 D → ∀ 𝔱 x, AuxNs6081 D 𝔱 x → ∃ (k : aux_sym_6424) (N : ℕ), FiniteDimensional ℚ k ∧ 0 < N ∧
  ∀ (p : ℕ) [Fact p.Prime] (u : aux_sym_10408 p), ¬ p ∣ N → One u.v k → ∀ σ ∈ u.G ∅, ∀ (z : ℤ_[p]ˣ) (a : aux_sym_5046 D.n ℤ_[p]), complexDef_562 σ z →
    aux_sym_7954 (S.C D) σ x x a → (aux_decl_331 a).map u.j = 1 + ((u.j z.1.1)⁻¹ - 1) • D.aux_sym_68 x + (u.j z.1.1 - 1) • D.pm x

variable {n : ℕ} {δ : aux_sym_5046 n ℚ} {b : ℂ} {z : aux_sym_3583 n ℂ}
theorem alg_hom_complex_eq_of_poly_lem_2 (P : ℚ[X]) : aux_decl_38 (aeval δ P) = aeval (aux_decl_38 δ) (P.map (algebraMap ℚ ℂ)) :=
  ((aeval_map_algebraMap ℂ _ _).trans (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ P)).symm
theorem ev (h : aux_decl_38 δ *ᵥ z = b • z) (P : ℚ[X]) : aux_decl_38 (aeval δ P) *ᵥ z = aeval b P • z := by rw [alg_hom_complex_eq_of_poly_lem_2, aeval_eval_eq_of_poly_lem_12 h, eval_map_algebraMap]
theorem aux_eq_zero_lem_612 : aux_decl_38 (0 : aux_sym_5046 n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem aux_iff_lem_1011 : b ∈ aux_sym_638 δ ↔ ∃ z ≠ 0, aux_decl_38 δ *ᵥ z = b • z := ⟨fun h => by
  obtain ⟨z, z0, e⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly (aux_decl_38 δ) b).symm.trans
    ((congrArg (Polynomial.eval b) (charpoly_map δ (algebraMap ℚ ℂ))).trans ((eval_map_algebraMap _ b).trans
      (aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly_dvd_charpoly δ) (mem_rootSet.1 h).2))))
  exact ⟨z, z0, by rw [sub_mulVec, sub_eq_zero] at e; rw [← e]; exact _root_.funext fun i => by simp [mulVec_diagonal]⟩,
  fun ⟨z, z0, e⟩ => mem_rootSet.2 ⟨minpoly.ne_zero_of_finite ℚ δ, (smul_eq_zero.1 ((ev e _).symm.trans (by
    rw [minpoly.aeval, aux_eq_zero_lem_612, zero_mulVec]))).resolve_right z0⟩⟩
theorem le_of_complex_lem_83 {p : ℕ} {v : AuxNs5604 p} {A : aux_sym_5046 n ℂ} {r s : ℝ} (h : ∀ i j, v.ν (A i j) ≤ r) (k : ∀ i, v.ν (z i) ≤ s) (i : Fin n) :
    v.ν ((A *ᵥ z) i) ≤ r * s :=
  have aux_sym_6612 := (v.ν.nonneg _).trans (h i i)
  sum_induction (s := univ) _ (fun x => v.ν x ≤ r * s) (fun _ _ a b => (v.aux_sym_2268 _ _).trans (max_le a b))
    (v.ν.map_zero.trans_le (mul_nonneg aux_sym_6612 ((v.ν.nonneg _).trans (k i)))) fun c _ =>
      (map_mul _ _ _).trans_le (mul_le_mul (h i c) (k c) (v.ν.nonneg _) aux_sym_6612)

theorem aux_lem_1890 (aux_sym_8421 : aux_sym_2902.aux_sym_3388) (sep : auxDef_13919) (aux_sym_1524 : detNormAevalDef) (fin : auxDef_5734) (good : auxDef_1748) (S : aux_sym_10109) (ord : auxDef_6686 S) : primeDef_170 S :=
    fun D aux_sym_10991 𝔱 x mt => by
  obtain ⟨k₁, _, ord⟩ := ord D aux_sym_10991
  obtain ⟨δ, sp, aux_sym_5331, P, hP⟩ := sep D 𝔱 x mt
  obtain ⟨N, aux_sym_3759, ord⟩ := ord 𝔱 x δ mt sp
  have le : D.aux_decl_364 x ≤ 𝔱 := sInf_le mt.1.2
  obtain ⟨k₀, h₀, -⟩ := (good D (S.C D)).2 x ⟨mt.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact (mt.2 b).1 (le hb) a (le ha))⟩
  have := h₀.2.1
  have := (aux_lem_31479 δ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := aux_sym_638 δ) fun b h => IsAlgebraic.isIntegral ⟨_, mem_rootSet.1 h⟩
  obtain ⟨k, _, aux_sym_7472, l⟩ : ∃ k : aux_sym_6424, FiniteDimensional ℚ k ∧ (S.C D).AuxStruct101 k x ∧ k₁ ⊔ IntermediateField.adjoin ℚ (aux_sym_638 δ) ≤ k :=
    ⟨k₀ ⊔ _, inferInstance, ⟨h₀.1, inferInstance, le_sup_left (a := k₀) h₀.2.2.1, fun i j => le_sup_left (a := k₀) (h₀.2.2.2 i j)⟩,
      le_sup_right⟩
  choose! u mk using (aux_sym_8421 D _ k x aux_sym_7472).2.1
  have nm : ∀ ψ, AuxNs742 D 𝔱 ψ → ∀ b ∈ aux_sym_638 ψ, ‖b‖ = 1 := fun ψ h => (aux_sym_1524 D x mt.1.1 ψ h.1.1 h.2.1 (aux_lem_31391 (W := LinearMap.eqLocus
    (aux_sym_4062 ψ).mulVecLin LinearMap.id).2 (fun a m => (eq_of_matrix_lem_481 ψ a).trans (congrArg aux_sym_8218 (h.2.2 a m))) mt.1.2.2)).2.2.1
  have eA : ∀ {z b}, aux_decl_38 δ *ᵥ z = b • z → D.aux_sym_905 x *ᵥ z = P.eval b • z := fun h => hP ▸ aeval_eval_eq_of_poly_lem_12 h P
  have : ∀ b, ∃ w : ℤ, (w = 0 ∨ w = 1 ∨ w = -1) ∧ (b ∈ aux_sym_638 δ → P.eval b = -I * w) := fun b => by
    by_cases m : b ∈ aux_sym_638 δ; swap
    · exact ⟨0, .inl rfl, fun x => (m x).elim⟩
    obtain ⟨z, z0, e⟩ := aux_iff_lem_1011.1 m
    have c := congrArg (· *ᵥ z) (show D.aux_sym_905 x ^ 3 = -D.aux_sym_905 x from complex_eq_lem_155 (aux_sym_122.aux_sym_4841 mt.1.1))
    simp only [pow_three, ← mulVec_mulVec, eA e, mulVec_smul, neg_mulVec, smul_smul, ← neg_smul] at c
    replace c := smul_left_injective ℂ z0 c
    rcases mul_eq_zero.1 (show P.eval b * ((P.eval b + I) * (P.eval b - I)) = 0 by
      linear_combination c - P.eval b * I_mul_I) with h | h
    · exact ⟨0, .inl rfl, fun _ => by simp [h]⟩
    rcases mul_eq_zero.1 h with h | h
    · exact ⟨1, .inr (.inl rfl), fun _ => by simp [eq_neg_of_add_eq_zero_left h]⟩
    · exact ⟨-1, .inr (.inr rfl), fun _ => by simp [sub_eq_zero.1 h]⟩
  choose wt aux_sym_9490 hw using this
  have cg := fun M m => (fin D _ k x aux_sym_7472 M m).1
  have mu : ∀ M, 0 < M → ∀ σ σ', aux_sym_34 k σ → aux_sym_34 k σ' → aux_sym_2711 M (u (σ * σ') M) (u σ M * u σ' M) := fun M m σ σ' h h' =>
    cg M m _ _ _ (mk _ ((aux_decl_371 k).mul_mem h h')) ((S.C D).mul _ _ _ _ _ _ _ (mk _ h') (mk _ h))
  obtain ⟨N', aux_sym_10678, H⟩ := complex_le_of_poly_coprime_lem (δ := δ) (wt := wt) (k := k) (u := u) aux_sym_3759 (fun b m => ⟨l (le_sup_right (a := k₁)
      (IntermediateField.subset_adjoin _ _ m)), nm δ sp.1 b m, by
      obtain ⟨z, z0, e⟩ := aux_iff_lem_1011.1 m
      have st : ∀ (A : aux_sym_5046 D.n ℝ) (c : ℂ), A.map ofReal *ᵥ z = c • z → A.map ofReal *ᵥ star z = star c • star z := fun A c h => by
        rw [← star_smul, ← h]; exact _root_.funext fun i => by simp [mulVec, dotProduct]
      have e1 := (eA (st (aux_sym_4062 δ) b e)).symm.trans ((congrArg (· *ᵥ star z) (complex_eq_lem_106 x)).trans (st _ _ ((congrArg (· *ᵥ z) (complex_eq_lem_106 x)).symm.trans (eA e))))
      replace e1 := smul_left_injective ℂ (star_ne_zero.2 z0) e1
      rw [show star b = b⁻¹ from (Complex.inv_eq_conj (nm δ sp.1 b m)).symm, hw b m, hw _ (aux_lem_9174 (P := 0) m (nm δ sp.1 b m)).1] at e1
      exact Int.cast_injective (α := ℂ) (mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) (e1.trans (by simp)))⟩)
    (fun σ h => ((S.C D).wf _ _ _ _ (mk σ h)).2.2.1) (fun M m => ⟨mu M m, (fin D _ k x aux_sym_7472 M m).2.imp fun E h =>
      ⟨h.1, fun σ a b => h.2 σ _ b (mk σ a)⟩⟩) fun q w nd o => by
      obtain ⟨ψ, i, e, s⟩ := ord q w _ nd (o.mono l) (mk _ o.aux_sym_35)
      obtain ⟨Q, rfl⟩ := aux_sym_5331 ψ i
      refine ⟨Q, fun b m => ?_, e⟩
      obtain ⟨z, z0, h⟩ := aux_iff_lem_1011.1 m
      exact ⟨nm _ i _ (aux_iff_lem_1011.2 ⟨z, z0, ev h Q⟩), s z _ _ z0 (by
        rw [aux_sym_8511, smul_mulVec, show ad D.L ℂ (aux_sym_135 x) *ᵥ z = _ from eA h, hw b m, smul_smul, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]) (ev h Q)⟩
  refine ⟨k, N', ‹_›, aux_sym_10678, fun p _ U nd o σ g ζ a ch ⟨w, aux_sym_4542, ha⟩ => ?_⟩
  obtain ⟨l, H⟩ := H p U.v nd o
  have h_step_18179 : aux_sym_34 k σ := fun c m => A.eq_of_complex_lem_251 U.v g.1 (o.2 c m)
  refine eq_of_poly_complex_lem_4 sp.2.2.1.map ((alg_hom_complex_eq_of_poly_lem_2 _).symm.trans (by rw [minpoly.aeval, aux_eq_zero_lem_612])) fun b z h _ => ?_
  rcases eq_or_ne z 0 with rfl | z0
  · rw [mulVec_zero, mulVec_zero]
  have m := aux_iff_lem_1011.2 ⟨z, z0, h⟩
  refine Eq.trans (b := U.j ζ.1.1 ^ wt b • z) ?_ (by
    have e := eA h
    simp only [AuxStruct54.aux_sym_68, AuxStruct54.pm, add_mulVec, sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, e, mulVec_smul,
      hw b m, smul_smul]
    rcases aux_sym_9490 b with t | t | t <;> simp only [t, zpow_zero, zpow_one, _root_.zpow_neg, Int.cast_zero, Int.cast_one, Int.cast_neg,
      mul_neg, neg_mul, mul_one, mul_zero, neg_neg, I_mul_I] <;> module)
  obtain ⟨c, i, c1, aux_sym_7014⟩ := aux_sym_168 U.v z0
  refine smul_right_injective _ (left_ne_zero_of_mul_eq_one c1) ?_
  replace h : aux_decl_38 δ *ᵥ (c • z) = b • c • z := by rw [mulVec_smul, h, smul_comm]
  simp only [← mulVec_smul, smul_comm c]
  generalize c • z = z at h aux_sym_7014
  refine _root_.funext fun i => sub_eq_zero.1 (U.v.ν.eq_zero.1 ((U.v.ν.nonneg _).eq_of_not_lt' fun t => ?_))
  obtain ⟨J, aux_sym_5952⟩ := exists_pow_lt_of_lt_one t (aux_lem_102 U.v)
  refine aux_sym_5952.not_ge (le_trans ?_ (pow_le_pow_of_le_one (U.v.ν.nonneg _) (aux_lem_102 U.v).le J.le_succ))
  have M0 := pow_pos U.v.hp.1.pos (J + 1)
  have r1 : U.v.ν p ^ (J + 1) < 1 := pow_lt_one₀ (U.v.ν.nonneg _) (aux_lem_102 _) J.succ_ne_zero
  let κ := U.j.comp PadicInt.Coe.ringHom
  have aux_sym_3308 : ∀ {y : ℤ_[p]}, (p : ℤ_[p]) ^ (J + 1) ∣ y → U.v.ν (κ y) ≤ U.v.ν p ^ (J + 1) := by
    rintro _ ⟨y, rfl⟩
    rw [map_mul, map_pow, map_natCast, map_mul, map_pow]
    exact mul_le_of_le_one_right (by positivity) ((U.hj _).2.trans_le y.2)
  have aux_sym_9322 : ∀ {A B : aux_sym_5046 D.n ℤ}, aux_sym_2711 (p ^ (J + 1)) A B → ∀ i j, U.v.ν ((A.map Int.cast - B.map Int.cast : aux_sym_5046 D.n ℂ) i j) ≤ U.v.ν p ^ (J + 1) :=
    fun {A B} h i j => by simpa using aux_sym_3308 (y := ((A - B) i j : ℤ)) (by simpa using map_dvd (Int.castRingHom ℤ_[p]) (h i j))
  have ap : ∀ y : ℤ_[p]ˣ, U.v.ν (κ y ^ wt b) = 1 ∧ U.v.ν ((y.1.appr (J + 1) : ℂ) ^ wt b / κ y ^ wt b - 1) ≤ U.v.ν p ^ (J + 1) := fun y => by
    have aux_sym_2778 : U.v.ν (κ y) = 1 := (U.hj _).2.trans (PadicInt.norm_units y)
    refine ⟨by rw [map_zpow₀, aux_sym_2778, _root_.one_zpow], div_zpow _ (κ y) _ ▸ aux_le_lem_4178 r1 ?_ _⟩
    rw [div_sub_one (U.v.ν.ne_zero_iff.1 (aux_sym_2778.trans_ne one_ne_zero)), map_div₀, aux_sym_2778, div_one, U.v.ν.map_sub, ← map_natCast κ, ← map_sub]
    exact aux_sym_3308 (Ideal.mem_span_singleton.1 (PadicInt.appr_spec _ _))
  obtain ⟨l1, H1⟩ := H U.v.σ J _ o.aux_sym_35 ⟨one_pos, fun y _ h => (pow_one p).symm ▸ (U.v.fr y).2 h⟩ (A.aux_lem_20580 _ _) b m
  obtain ⟨-, H2⟩ := H (σ * U.v.σ) J (ζ.1.appr (J + 1) * (A.aux_sym_4076 p U.v.σ).1.appr (J + 1)) ((aux_decl_371 k).mul_mem h_step_18179 o.aux_sym_35)
    ⟨one_pos, fun y _ h => by
      obtain ⟨c, m, e⟩ := U.aux_sym_4978.2 _ ((U.v.fr y).1.trans_le h)
      have := Top.AuxNs6648.aux_lt_lem_84 U.v.aux_sym_2268 (Top.AuxNs6648.aux_lt_lem_264 U.v.aux_sym_2268 ((g.1 _).trans_lt e) e) ((U.v.fr y).2 h)
      rwa [map_sub σ, g.2.1 c m, sub_sub_sub_cancel_right, sub_add_sub_cancel, ← congrArg (y ^ ·) (pow_one p)] at this⟩
    (fun y h => (congrArg σ (A.aux_lem_20580 _ _ y h)).trans (by rw [map_pow, ch _ y h, pow_mul])) b m
  obtain ⟨a1, a2⟩ := ap (A.aux_sym_4076 p U.v.σ)
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := ap ζ
  replace a2 := Top.AuxNs6648.aux_lem_337 U.v.aux_sym_2268 (a2.trans_lt r1)
  rw [add_sub_cancel, map_div₀, a1, div_one] at a2
  rw [div_sub_one (U.v.ν.ne_zero_iff.1 (aux_sym_8407.trans_ne one_ne_zero)), map_div₀, aux_sym_8407, div_one] at aux_sym_6691
  have un : ∀ y, U.v.ν (l b * ((A.aux_sym_4076 p U.v.σ).1.appr (J + 1) : ℂ) ^ wt b * y) = U.v.ν y := fun y => by
    rw [map_mul, map_mul, l1, a2, one_mul, one_mul]
  have ad : ∀ {y y'}, U.v.ν y ≤ U.v.ν p ^ (J + 1) → U.v.ν y' ≤ U.v.ν p ^ (J + 1) → U.v.ν (y + y') ≤ U.v.ν p ^ (J + 1) :=
    fun a b => (U.v.aux_sym_2268 _ _).trans (max_le a b)
  have s1 := (un _).trans_le ((le_of_complex_lem_83 (A := (aux_decl_331 a).map U.j - (w _).map Int.cast) (fun i j => (congrArg U.v.ν ((map_sub κ _ _).trans
    (congrArg (_ - ·) (map_intCast κ _)))).symm.trans_le (aux_sym_3308 (ha _ i j))) aux_sym_7014 i).trans_eq (mul_one _))
  have s2 := (un _).trans_le ((le_of_complex_lem_83 (aux_sym_9322 (cg _ M0 _ _ _ aux_sym_4542 (mk σ h_step_18179))) aux_sym_7014 i).trans_eq (mul_one _))
  have aux_sym_7098 := (le_of_complex_lem_83 (A := (u σ (p ^ (J + 1))).map Int.cast) (fun _ _ => Top.AuxNs6648.aux_lem_1645 U.v.aux_sym_2268 _) (H1 z h aux_sym_7014) i).trans_eq (one_mul _)
  have aux_sym_9858 := (le_of_complex_lem_83 (aux_sym_9322 (mu _ M0 _ _ h_step_18179 o.aux_sym_35)) aux_sym_7014 i).trans_eq (mul_one _)
  have aux_sym_4813 := (un _).trans_le (((map_mul _ _ (z i)).trans_le (mul_le_of_le_one_right (U.v.ν.nonneg _) (aux_sym_7014 i))).trans aux_sym_6691)
  refine (un _).symm.trans_le ((congrArg U.v.ν ?_).trans_le (ad (ad (Top.AuxNs6648.aux_lem_350 U.v.aux_sym_2268 (Top.AuxNs6648.aux_lem_350 U.v.aux_sym_2268 (ad s1 s2) aux_sym_7098) aux_sym_9858)
    (H2 z h aux_sym_7014 i)) aux_sym_4813))
  rw [show (u σ _ * u U.v.σ _).map (Int.cast : ℤ → ℂ) = _ * _ from Matrix.map_mul (f := Int.castRingHom ℂ)]
  simp only [sub_mulVec, mulVec_sub, mulVec_smul, ← mulVec_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, mul_zpow,
    Int.coe_castRingHom]
  change _ * (_ - κ ζ ^ wt b * _) = _
  ring

end aux_sym_6671.AuxNs2111.G
