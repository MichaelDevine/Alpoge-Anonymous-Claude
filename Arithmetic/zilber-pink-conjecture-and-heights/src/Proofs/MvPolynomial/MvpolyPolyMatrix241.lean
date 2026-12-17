import Proofs.MvPolynomial.MvpolyPolyMatrixLe17
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly110
import Proofs.MvPolynomial.MvpolyPolyMatrix176
import Proofs.Polynomial.PolyMatrixTraceEq9
import Proofs.Galois.GaloisIntermediateFieldNumberField56

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.AuxNs4391
open Matrix Polynomial aux_sym_6671.L aux_sym_6671.aux_sym_2639.AuxNs3977
open aux_sym_6929 (AuxNs2394)
open aux_sym_6929.aux_sym_4990 (aux_sym_192 aux_decl_282 aux_sym_3596 aux_decl_40 complex_iff_lem_88 aux_lem_4604 aux_lem_13630 aux_eq_lem_15303)
open aux_sym_7836 (aux_sym_3395 aux_sym_10647)
variable {D : AuxStruct54} {U : aux_sym_5898 D.n} {x y : aux_sym_3583 D.n ℝ}

abbrev aux_sym_3836 {n : ℕ} (a : aux_sym_3583 n ℚ) : aux_sym_3583 n ℂ := Rat.castHom ℂ ∘ a
theorem poly_complex_le_lem_5 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (D : AuxStruct54) : ∃ c : ℕ, ∀ x ∈ D.X, ∀ (a : aux_sym_3583 D.n ℤ) (B : ℕ), aux_sym_2902.aux_sym_8701 D x (aux_sym_7755 a) → |a ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ a| ≤ B →
    ∃ (P : ℚ[X]) (N : ℕ), N ≤ (B + 2) ^ c ∧ D.Hom D (aeval (ad D.L ℚ (aux_sym_7755 a)) P) ∧ aux_sym_10647 N (aeval (ad D.L ℚ (aux_sym_7755 a)) P) ∧
      aeval (0 : ℂ) P = 1 ∧ Set.InjOn (aeval · P) (aux_sym_5458 ((ad D.L ℚ (aux_sym_7755 a)).map (Rat.cast : ℚ → ℂ))) := by
  obtain ⟨c, E⟩ := aux_lem_31456 a2 (1 + D.n + D.n)
  obtain ⟨c', b⟩ := aux_sym_2902.aux_sym_5562.aux_decl_11 ((C (c + 1) * ((C D.n * (X + 1) + 2) ^ c * C ((c + 1) ^ c))) ^ 2)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at b
  refine ⟨c', fun x hx a B H k => ?_⟩
  have aux_sym_1323 : ad D.L ℚ (aux_sym_7755 a) = aux_sym_3395 (ad D.L ℤ a) := (aux_sym_2962.AuxNs5446.aux_eq_lem_10227 (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (aux_sym_7755 a)).map (Rat.cast : ℚ → ℂ) = (ad D.L ℤ a).map (Int.castRingHom ℂ) :=
    aux_sym_1323 ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨s1, s2, aux_sym_7098⟩ := AuxNs3977.aux_sym_251 (ad D.L ℤ a)
  replace E := fun (t : ℕ) (k : ∀ (μ : ℂ) v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v = μ • v → v ≠ 0 → ‖μ‖ ≤ t) =>
    E _ t s1 s2 fun μ m => ⟨(aux_sym_7098 μ m).1, by
      obtain rfl | ⟨v, z, e | e⟩ := m
      exacts [by simp, k μ v e z, norm_neg μ ▸ k _ v (by rw [neg_smul, ← e, neg_mulVec, neg_neg]) z], (aux_sym_7098 μ m).2⟩
  obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (B + 1)) fun μ v e z => (norm_le_of_trace_complex_lem (t := B) (aux_lem_13689 (aux_sym_10142 hx)) (aux_decl_436 hx H) (by
    rw [← trace_eq_lem_82, show aux_sym_8218 (aux_sym_7755 a) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_8218 (aux_sym_7755 a) = (a ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ a : ℤ) by
      simp [aux_sym_8218, aux_sym_7755, aux_sym_9261, mulVec, dotProduct]]
    exact_mod_cast k) (by
      rw [aux_eq_lem_11692, ← e, ← hA]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _)) z).trans_eq (by push_cast; rfl)
  obtain ⟨-, -, aux_sym_10939, -, u4, -, h_step_45198⟩ := u.sz
  have e : ∀ p : ℤ[X], aeval (z₀ : ℚ) p = (p.eval (z₀ : ℤ) : ℤ) := fun p => aeval_algebraMap_apply_eq_algebraMap_eval (z₀ : ℤ) p
  have n : aeval (z₀ : ℚ) q ≠ 0 := e q ▸ Int.cast_ne_zero.2 h_step_45198
  have n' := (Rat.cast_ne_zero (α := ℂ)).2 n
  have i0 : aeval (0 : ℂ) (aux_sym_2072 P q z₀) = 1 := by rw [(aux_sym_9077 P q z₀ 0).1, u.zero (.inl rfl), ← (aux_sym_9077 P q z₀ 0).2, inv_mul_cancel₀ n']
  obtain ⟨aux_sym_7635, aux_sym_4725, -⟩ := aux_sym_369 hx H hA i0 fun μ m ν m' l => by
    have := congrArg (eval ((z₀ : ℚ) : ℂ)) (u.mul μ m ν m' l)
    rw [eval_mul, eval_mul, ← (aux_sym_9077 P q z₀ 0).2] at this
    rw [(aux_sym_9077 P q z₀ _).1, (aux_sym_9077 P q z₀ _).1, (aux_sym_9077 P q z₀ _).1, mul_mul_mul_comm, ← this]
    field_simp
  have d : ∀ M : aux_sym_5046 D.n ℤ, aux_sym_3395 (q.eval (z₀ : ℤ) • (aeval (M.map C) P).map (eval (z₀ : ℤ))) =
      (((q.eval (z₀ : ℤ)).natAbs ^ 2 : ℕ) : ℚ) • aeval (aux_sym_3395 M) (aux_sym_2072 P q z₀) := fun M => by
    rw [aux_sym_7609, smul_smul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, ← e, sq, mul_inv_cancel_right₀ n]
    exact Matrix.ext fun i j => by simp only [aux_sym_3395, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, e]
  refine ⟨_, (q.eval (z₀ : ℤ)).natAbs ^ 2, (Nat.pow_le_pow_left (Int.ofNat_le.1 ?_) 2).trans (b B), aux_sym_7635.2.2,
    ⟨pow_pos (Int.natAbs_pos.2 h_step_45198) 2, (isUnit_det_of_right_inverse aux_sym_4725).ne_zero, _, _, aux_sym_1323 ▸ d _, (d (-ad D.L ℤ a)).trans (by
      rw [inv_eq_right_inv aux_sym_4725, aux_sym_1323, aux_sym_3395, Matrix.map_neg _ Int.cast_neg]; rfl)⟩, i0, hA ▸ fun μ m ν m' t => u.inj m m' (by
    simp only [(aux_sym_9077 P q z₀ _).1] at t
    exact mul_left_cancel₀ (inv_ne_zero n') t)⟩
  rw [Int.natCast_natAbs, eval_eq_sum_range' (Nat.lt_succ_of_le aux_sym_10939.1), Finset.sum_range]
  exact aux_sym_2902.aux_sym_5562.aux_sym_2926 (fun i => aux_sym_10939.2 i) fun i => by
    exact_mod_cast (Nat.pow_le_pow_left (u4.trans c.le_succ) _).trans (Nat.pow_le_pow_right c.succ_pos i.is_le)

theorem mvpoly_complex_ne_zero_lem_16 (aux_sym_8261 : mvpolyMatrixAevalDef) (D : AuxStruct54) : ∃ κ, ∀ a, ∃ Q : MvPolynomial (Fin D.n) ℚ, Q.totalDegree ≤ κ ∧ MvPolynomial.eval a Q ≠ 0 ∧
    ∀ t, MvPolynomial.eval t Q ≠ 0 → aux_decl_579 (ad D.L ℂ (aux_sym_3836 a)) ≤ aux_decl_579 (ad D.L ℂ (aux_sym_3836 t)) := by
  choose 𝒬 h using aux_sym_8261 D.n
  choose s s1 s2 using fun m => aux_lem_2050 (𝒬 m)
  obtain ⟨φ, e⟩ : ∃ φ : MvPolynomial (Fin D.n × Fin D.n) ℤ → MvPolynomial (Fin D.n) ℚ, ∀ a Q, MvPolynomial.eval a (φ Q) = 0 ↔
      MvPolynomial.aeval (fun i => ad D.L ℂ (aux_sym_3836 a) i.1 i.2) Q = 0 := ⟨MvPolynomial.aeval fun i => ad D.L _ MvPolynomial.X i.1 i.2, fun a Q => by
    rw [← Rat.cast_eq_zero (α := ℂ), show aux_sym_3836 a = (Rat.castHom ℂ).comp (MvPolynomial.eval a) ∘ MvPolynomial.X from
      funext fun i => by simp, ← aux_decl_282]
    exact Eq.congr_left (MvPolynomial.comp_aeval_apply _ ((Rat.castHom ℂ).comp (MvPolynomial.eval a)).toIntAlgHom Q)⟩
  refine ⟨(Finset.range D.n).sup fun m => (s m).sup fun Q => (φ Q).totalDegree, fun a => ?_⟩
  rcases k : aux_decl_579 (ad D.L ℂ (aux_sym_3836 a)) with _ | m
  · exact ⟨1, by simp, by simp, fun _ _ => Nat.zero_le _⟩
  · obtain ⟨Q, p⟩ := not_forall.1 fun p => (k.ge.trans ((h m ℂ _).2 (s2 m _ p))).not_gt m.lt_succ_self
    rw [Classical.not_imp] at p
    exact ⟨φ Q, (Finset.le_sup (f := fun Q => (φ Q).totalDegree) p.1).trans (Finset.le_sup (f := fun m => (s m).sup fun Q =>
      (φ Q).totalDegree) (Finset.mem_range.2 (k.ge.trans (aux_sym_10463 _)))), mt (e a Q).1 p.2,
      fun t n => not_le.1 fun l => n ((e t Q).2 ((h m ℂ _).1 l Q (s1 m p.1)))⟩

def AuxStruct77 (D : AuxStruct54) (U : aux_sym_5898 D.n) (y : aux_sym_3583 D.n ℝ) (B : ℕ) : Prop := ∃ t, ∃ x ∈ D.aux_sym_179 U y, aux_sym_2902.AuxNs2409 D U t x ∧ |t ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ t| ≤ B ∧
  (∀ b, ad D.L ℚ (aux_sym_7755 t) *ᵥ b = 0 → b ∈ U) ∧ ∀ a ∈ U, aux_decl_579 (ad D.L ℂ (aux_sym_3836 a)) ≤ aux_decl_579 (ad D.L ℂ (aux_sym_3836 (aux_sym_7755 t)))
theorem aux_decl_16 (lv : F.aux_sym_3085) (aux_sym_6849 : F.aux_sym_11004) {γ : aux_sym_5527 D.n} (g : auxDef_4889 D.L D.y₀ γ) (o : D.aux_sym_5787 U y) {B : ℕ}
    (h : AuxStruct77 D (U.map (aux_sym_5088 γ).mulVecLin) (aux_sym_47 γ y) B) : AuxStruct77 D U y B := by
  obtain ⟨t, x, m, p, b, k, l⟩ := h
  rw [← (aux_sym_122.aux_sym_79 lv aux_sym_6849 g o).2.1] at m
  obtain ⟨x, m, rfl⟩ := m
  obtain ⟨t, rfl⟩ : ∃ s, aux_sym_7426 ℤ γ *ᵥ s = t := ⟨aux_sym_7426 ℤ γ⁻¹ *ᵥ t, by rw [mulVec_mulVec, (aux_eq_lem_10532 γ).1, one_mulVec]⟩
  have e : aux_sym_7755 (aux_sym_7426 ℤ γ *ᵥ t) = aux_sym_7426 ℚ γ *ᵥ aux_sym_7755 t := aux_sym_192 (Int.castRingHom ℚ) _ _
  have i {R : Type} [CommRing R] {a b : aux_sym_3583 D.n R} (h : aux_sym_7426 R γ *ᵥ a = aux_sym_7426 R γ *ᵥ b) : a = b := by
    rw [← one_mulVec a, ← (aux_eq_lem_10532 γ).2, ← mulVec_mulVec, h, mulVec_mulVec, (aux_eq_lem_10532 γ).2, one_mulVec]
  have u {a} (h : aux_sym_7426 ℚ γ *ᵥ a ∈ U.map (aux_sym_5088 γ).mulVecLin) : a ∈ U := h.elim fun b q => i (R := ℚ) q.2 ▸ q.1
  have v (a) : aux_decl_579 (ad D.L ℂ (aux_sym_3836 (aux_sym_7426 ℚ γ *ᵥ a))) = aux_decl_579 (ad D.L ℂ (aux_sym_3836 a)) := by
    rw [show aux_sym_3836 (aux_sym_7426 ℚ γ *ᵥ a) = aux_sym_7426 ℂ γ *ᵥ aux_sym_3836 a from (aux_sym_192 _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Rat.cast_intCast _)),
      aux_sym_10576.aux_eq_lem_13733 (aux_eq_lem_13218 g) (aux_eq_lem_10532 γ).1]
    exact congrArg Set.ncard (spectrum.units_conjugate (u := ⟨_, _, (aux_eq_lem_10532 γ).1, (aux_eq_lem_10532 γ).2⟩))
  rw [aux_sym_2902.AuxNs2409, e] at p
  rw [e] at k l
  refine ⟨t, x, m, ⟨u p.1, fun a q z => i ?_⟩, ?_, fun b z => u (k _ (by rw [← aux_sym_10576.aux_sym_1028 (aux_eq_lem_13218 g), z, mulVec_zero])),
    fun a q => by simpa only [v] using l (aux_sym_7426 ℚ γ *ᵥ a) ⟨a, q, rfl⟩⟩
  · have := p.2 (aux_sym_7426 ℚ γ *ᵥ a) ⟨a, q, rfl⟩ (by rw [← aux_sym_10576.aux_sym_1028 (aux_eq_lem_13218 g), z, mulVec_zero])
    rw [aux_sym_10576.aux_sym_1028 (aux_eq_lem_13218 g), mulVec_zero, ← this, ← eq_of_matrix_lem_481]
    exact congrArg _ (congrFun (aux_sym_122.aux_eq_lem_9447 γ) _).symm
  · rwa [← aux_eq_lem_15457 g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem aux_lem_8055 (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_6849 : F.aux_sym_11004) (re : auxDef_12687) (aux_sym_2767 : auxDef_1901) (aux_sym_2030 : auxDef_1770) (aux_sym_8261 : mvpolyMatrixAevalDef) (D : AuxStruct54) :
    ∃ c : ℕ, ∀ y U (B : ℕ), D.aux_sym_5787 U y → D.AuxNs313 U B → aux_sym_9930 D U → AuxStruct77 D U y ((B + 2) ^ c) := by
  obtain ⟨c, PP, c0, re⟩ := re D
  choose K aux_sym_2767 using fun P => aux_sym_2902.aux_sym_463.aux_sym_1650 (D := D) aux_sym_2767 P c0
  obtain ⟨c1, aux_sym_2030⟩ := aux_sym_2030 D
  obtain ⟨κ, aux_sym_8261⟩ := mvpoly_complex_ne_zero_lem_16 aux_sym_8261 D
  obtain ⟨s, hs⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n => (aux_sym_9261 D.L ℤ p.1 p.2).natAbs
  obtain ⟨e, he⟩ := aux_sym_2902.aux_sym_5562.aux_decl_11 (C D.n * ((C (PP.sup K) * X ^ 2 + C (D.n + κ) + 2) ^ c1 * (C D.n * (C s *
    (C (PP.sup K) * X ^ 2 + C (D.n + κ) + 2) ^ c1))))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he
  refine ⟨e, fun y U B o de aux_sym_4537 => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := aux_sym_298.aux_sym_9507.aux_lem_7335 hγ
  refine aux_decl_16 lv aux_sym_6849 g o ?_
  replace o := (aux_sym_122.aux_sym_79 lv aux_sym_6849 g o).1
  replace de := aux_sym_122.aux_lem_17073 g de
  replace aux_sym_4537 : aux_sym_9930 D (U.map (aux_sym_5088 γ).mulVecLin) := aux_sym_4537.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : aux_sym_7426 ℚ γ *ᵥ aux_sym_7426 ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (aux_eq_lem_10532 γ).1, one_mulVec]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (aux_eq_lem_10532 γ).2, ← mulVec_mulVec, aux_sym_10576.aux_sym_1028 (aux_eq_lem_13218 g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  generalize U.map (aux_sym_5088 γ).mulVecLin = U at o de aux_sym_4537
  generalize aux_sym_47 γ y = y at o hr
  obtain ⟨G, g1, g2, aux_sym_8244⟩ := gen aux_sym_10256 o (aux_sym_4537.imp fun a h => ⟨h.1, fun b k => Submodule.mem_sup_left (h.2 b k)⟩)
  rw [sup_of_le_left (aux_sym_4537.elim fun a h b k => h.2 b (aux_iff_lem_1823.1 k a h.1))] at aux_sym_8244
  obtain ⟨_, ⟨a, m, rfl⟩, h_step_50511⟩ := BddAbove.exists_isGreatest_of_nonempty (S := (fun a => aux_decl_579 (ad D.L ℂ (aux_sym_3836 a))) '' (U : Set _))
    ⟨D.n, by rintro _ ⟨a, -, rfl⟩; exact aux_sym_10463 _⟩ ⟨_, 0, U.zero_mem, rfl⟩
  obtain ⟨Q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_sym_8261 a
  obtain ⟨t, x, m, p, n, b⟩ := aux_sym_2030 U y _ _ _ o (aux_sym_2902.aux_sym_5562.mono (aux_sym_2767 P U y B hr o de).1 (Nat.mul_le_mul_right _ (Finset.le_sup hP)))
    ((MvPolynomial.totalDegree_mul G Q).trans (Nat.add_le_add g1 aux_sym_1323)) (aux_sym_105 g2 ⟨a, m, aux_sym_1492⟩)
  rw [map_mul, mul_ne_zero_iff] at n
  replace b : ∀ i, |t i| ≤ ((PP.sup K * B ^ 2 + (D.n + κ) + 2) ^ c1 : ℕ) := fun i => by exact_mod_cast b i
  exact ⟨t, x, m, p, (aux_sym_2902.aux_sym_5562.aux_sym_2926 b fun i => aux_sym_2902.aux_sym_5562.aux_sym_2926 (fun j => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b).trans
    (Int.ofNat_le.2 (he B)), aux_sym_8244 _ p.1 n.1, fun a' m' => (h_step_50511 ⟨a', m', rfl⟩).trans (aux_sym_4257 _ n.2)⟩

theorem aux_sym_332 {n : ℕ} {L : MatrixSumStruct n} {𝔱 : aux_sym_5898 n} (R : AuxNs2394 L (aux_sym_13 𝔱)) : n ≤ R.m + Module.finrank ℚ 𝔱 := by
  have b := Module.finBasis ℚ 𝔱
  simpa using finrank_le_of_span_eq_top (R := ℂ) (v := Sum.elim R.z fun k => aux_sym_3836 (b k).1) (top_unique fun y _ => aux_lem_13630 R (aux_lem_4604 fun a m => by
    rw [show Rat.castHom ℂ ∘ a = ∑ k, (b.repr ⟨a, m⟩ k : ℂ) • aux_sym_3836 (b k).1 from funext fun i => by
      simpa [-Module.Basis.sum_repr] using congrArg (fun z : 𝔱 => (z.1 i : ℂ)) (b.sum_repr ⟨a, m⟩).symm]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr k, rfl⟩)) fun j => .inr (Submodule.subset_span ⟨.inl j, rfl⟩))

theorem aux_decl_513 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_6849 : F.aux_sym_11004) (re : auxDef_12687) (aux_sym_2767 : auxDef_1901) (aux_sym_2030 : auxDef_1770) (aux_sym_8261 : mvpolyMatrixAevalDef) (aux_sym_5923 : aux_sym_3065.auxDef_1249) : auxDef_7256 := by
  intro D
  obtain ⟨c, h⟩ := aux_lem_8055 lv aux_sym_10256 aux_sym_6849 re aux_sym_2767 aux_sym_2030 aux_sym_8261 D
  obtain ⟨c', el⟩ := poly_complex_le_lem_5 a2 D
  refine ⟨(c + 2) * c', fun y U B am de aux_sym_4537 => ?_⟩
  obtain ⟨t, x, m, p, b, k, l⟩ := h y U B (aux_lem_4423 am) de aux_sym_4537
  obtain ⟨P, N, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ := el x m.1 t _ (aux_sym_2902.aux_sym_463.aux_lem_313 p) b
  rw [aux_sym_2902.AuxNs2409] at p
  generalize aux_sym_7755 t = t at *
  obtain ⟨𝔱, e, h_step_7134⟩ : ∃ 𝔱 : aux_sym_5898 D.n, 𝔱 = LinearMap.ker (ad D.L ℚ t).mulVecLin ∧ ∀ a, a ∈ 𝔱 ↔ ad D.L ℚ t *ᵥ a = 0 := ⟨_, rfl, fun _ => Iff.rfl⟩
  have A (a) : (ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) = ad D.L ℂ (aux_sym_3836 a) := aux_decl_282 (Rat.castHom ℂ) a
  have tt : t ∈ 𝔱 := (h_step_7134 t).2 (aux_sym_6513 t)
  have hd (a) (q : a ∈ 𝔱) : aux_sym_2902.aux_sym_8701 D x a := p.2 a (k a ((h_step_7134 a).1 q)) (by rw [aux_eq_lem_10312, (h_step_7134 a).1 q, neg_zero])
  have aux_sym_4469 (s) : s ∈ aux_sym_13 𝔱 ↔ ad D.L ℂ (aux_sym_3836 t) *ᵥ s = 0 := ⟨fun q => aux_lem_4604 (V := LinearMap.ker (ad D.L ℂ (aux_sym_3836 t)).mulVecLin) (fun a q =>
    show ad D.L ℂ (aux_sym_3836 t) *ᵥ aux_sym_3836 a = 0 by rw [← aux_decl_282, ← aux_sym_192, (h_step_7134 a).1 q, aux_decl_40]) q, fun q => aux_lem_3956.2 fun φ => (h_step_7134 _).2 (funext fun i => by
      simpa [← A, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun q i))⟩
  have dg (a) (q : a ∈ 𝔱) := aux_decl_178 (B := ad D.L ℂ (aux_sym_3836 a)) fun M z => ex m.1 (hd a q) (A a) fun μ _ _ v w => (z μ v w).trans (zero_mulVec v).symm
  have cm (a) (q : a ∈ 𝔱) : ad D.L ℂ (aux_sym_3836 t) * ad D.L ℂ (aux_sym_3836 a) = ad D.L ℂ (aux_sym_3836 a) * ad D.L ℂ (aux_sym_3836 t) :=
    sub_eq_zero.1 (by rw [← aux_eq_lem_5927, (aux_sym_4469 _).1 (complex_iff_lem_88.2 q), aux_eq_zero_lem_1359])
  have on (a) (q : a ∈ 𝔱) := aux_sym_62 (cm a q) fun s => by
    rw [← aux_sym_8511, ← aux_sym_5935, show aux_sym_3836 t + (s : ℂ) • aux_sym_3836 a = aux_sym_3836 (t + s • a) from funext fun i => by simp]
    exact l _ (add_mem p.1 (U.smul_mem s (k a ((h_step_7134 a).1 q))))
  have aux_sym_1303 (a) (q : a ∈ 𝔱) : ∀ s ∈ aux_sym_13 𝔱, ad D.L ℂ (aux_sym_3836 a) *ᵥ s = 0 := dg a q _ (fun s w => (aux_sym_4469 _).2 (by
      rw [mulVec_mulVec, cm a q, ← mulVec_mulVec, (aux_sym_4469 s).1 w, mulVec_zero])) fun ν v w z r => by
    by_cases a0 : aux_sym_3836 a = 0
    · rw [a0, aux_eq_zero_lem_1359, zero_mulVec] at r; exact (smul_eq_zero_iff_left z).1 r.symm
    · exact congrArg Prod.snd (on a q (x₁ := (0, ν)) (x₂ := (0, 0)) ⟨v, z, ((aux_sym_4469 v).1 w).trans (zero_smul ℂ v).symm, r⟩
        ⟨_, a0, ((aux_sym_4469 _).1 (complex_iff_lem_88.2 q)).trans (zero_smul ℂ _).symm, (aux_sym_6513 _).trans (zero_smul ℂ _).symm⟩ rfl)
  obtain ⟨R⟩ := aux_sym_5923 _ D.L ℂ (aux_sym_13 𝔱) ⟨_, D.mem⟩ (fun s w => aux_lem_4604 (V := LinearMap.ker (ad D.L ℂ s).mulVecLin) fun a q =>
    show ad D.L ℂ s *ᵥ aux_sym_3836 a = 0 by rw [aux_eq_lem_10312, aux_sym_1303 a q s w, neg_zero]) fun s w => (aux_sym_4469 s).2 (dg t tt ((aux_sym_13 𝔱).comap (ad D.L ℂ (aux_sym_3836 t)).mulVecLin)
      (fun u r => show ad D.L ℂ (aux_sym_3836 t) *ᵥ ad D.L ℂ (aux_sym_3836 t) *ᵥ u ∈ aux_sym_13 𝔱 by rw [(aux_sym_4469 (ad D.L ℂ (aux_sym_3836 t) *ᵥ u)).1 r]; exact zero_mem _) (fun ν v r z q => by
        have := (aux_sym_4469 (ad D.L ℂ (aux_sym_3836 t) *ᵥ v)).1 r
        rw [q, mulVec_smul, q, smul_smul] at this
        exact mul_self_eq_zero.1 ((smul_eq_zero_iff_left z).1 this)) s
      ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 w _) (complex_iff_lem_88.2 tt)))
  have aux_sym_3994 (a) (q : a ∈ 𝔱) (j) := ((R.aux_sym_7358 _ (complex_iff_lem_88.2 q)).2 j).1
  have bi : Function.Injective fun o : Option (Fin R.m) => aeval (o.elim 0 (R.α · (aux_sym_3836 t))) P := by
    have z (j) : R.α j (aux_sym_3836 t) ≠ 0 := fun z => (R.aux_sym_3763 j).1 ((R.aux_sym_3763 j).2.1.symm.trans ((R.aux_sym_3763 j).2.2.2 _ ((aux_sym_4469 _).2 (by
      rw [aux_sym_3994 t tt, z, zero_smul]))))
    have s (o : Option (Fin R.m)) : o.elim 0 (R.α · (aux_sym_3836 t)) ∈ aux_sym_5458 ((ad D.L ℚ t).map (Rat.cast : ℚ → ℂ)) := by
      cases o with
      | none => exact .inl rfl
      | some j => exact .inr ⟨_, (R.aux_sym_3763 j).1, .inl (A t ▸ aux_sym_3994 t tt j)⟩
    rintro (_ | i) (_ | j) q <;> replace q := aux_sym_9878 (s _) (s _) q
    exacts [rfl, absurd q.symm (z j), absurd q (z i), congrArg some (R.inj i j (aux_lem_4604 (V := LinearMap.eqLocus (R.α i) (R.α j)) fun a w =>
      congrArg Prod.snd (on a w (x₁ := (_, _)) (x₂ := (_, _)) ⟨_, (R.aux_sym_3763 i).1, aux_sym_3994 t tt i, aux_sym_3994 a w i⟩ ⟨_, (R.aux_sym_3763 j).1, aux_sym_3994 t tt j, aux_sym_3994 a w j⟩ q)))]
  have d0 (s) (w : s ∈ aux_sym_13 𝔱) := aux_sym_2902.PolyMatrixNs23.ev (A := ad D.L ℚ t) (μ := 0) (A t ▸ ((aux_sym_4469 s).1 w).trans (zero_smul ℂ s).symm) P
  have d1 (j) := aux_sym_2902.PolyMatrixNs23.ev (A := ad D.L ℚ t) (A t ▸ aux_sym_3994 t tt j) P
  generalize aeval (ad D.L ℚ t) P = δ at *
  have aux_sym_638 {μ : ℂ} {v} (z : v ≠ 0) (q : δ.map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v) : aeval μ (minpoly ℚ δ) = 0 := by
    have := aux_sym_2902.PolyMatrixNs23.ev q (minpoly ℚ δ)
    rw [minpoly.aeval, Matrix.map_zero _ Rat.cast_zero, zero_mulVec] at this
    exact (smul_eq_zero_iff_left z).1 this.symm
  have us : U ≤ aux_sym_251 D U := fun a q => Submodule.subset_span ⟨1, fun z => Commute.one_left _, a, q, (one_mulVec a).symm⟩
  have h_step_23122 : 𝔱 ≤ U := fun a q => k a ((h_step_7134 a).1 q)
  refine ⟨x, 𝔱, δ, ⟨⟨⟨m.1, e ▸ aux_sym_2962.AuxNs5446.aux_decl_255.1, e ▸ aux_sym_2962.AuxNs5446.aux_decl_255.2 x (hd t tt)⟩, le_antisymm (fun a q => (h_step_7134 a).2 (aux_iff_lem_1823.1 q t tt))
    fun a q => aux_iff_lem_1823.2 fun s w => aux_sym_3596 (Rat.castHom ℂ) (by rw [aux_sym_192, aux_decl_282, aux_sym_1303 s w _ (complex_iff_lem_88.2 q), aux_decl_40]), fun a => ⟨fun q =>
      aux_sym_3596 (Rat.castHom ℂ) ((aux_sym_192 _ _ _).trans ((d0 _ (complex_iff_lem_88.2 q)).trans (by rw [aux_sym_9071, one_smul]))), fun q => complex_iff_lem_88.1 (aux_lem_13630 R le_rfl fun j =>
        .inl ?_)⟩⟩, ⟨aux_sym_6544, ⟨N, aux_sym_6929.aux_sym_4990.aux_sym_9569 le_rfl n1, aux_sym_1186⟩, aux_decl_321 fun r q => aux_sym_6929.aux_sym_4990.aux_sym_5879 (Rat.castHom ℂ) ?_, (aux_sym_332 R).trans (Nat.add_le_add_right ?_ _)⟩,
    ⟨m.1, aux_sym_2070.2 us m.2⟩, h_step_23122.trans (us.trans le_sup_left)⟩, h_step_23122⟩
  · have s : R.π j * δ.map (Rat.cast : ℚ → ℂ) = aeval (R.α j (aux_sym_3836 t)) P • R.π j := aux_eq_lem_15303 R (fun s w => by
      rw [← mulVec_mulVec, d0 s w, mulVec_smul, smul_mulVec, (R.aux_sym_3763 j).2.2.2 s w, smul_zero, smul_zero]) fun i => by
        rw [← mulVec_mulVec, d1, mulVec_smul, smul_mulVec]
        by_cases w : j = i
        · rw [w]
        · rw [(R.aux_sym_3763 i).2.2.1 j w, smul_zero, smul_zero]
    have := congrArg (R.π j *ᵥ Rat.castHom ℂ ∘ ·) q
    simp only [aux_sym_192, mulVec_mulVec] at this
    rw [Rat.coe_castHom, s, smul_mulVec] at this
    exact by_contra fun z => Option.some_ne_none j (bi ((smul_left_injective ℂ z (this.trans (one_smul _ _).symm)).trans aux_sym_9071.symm))
  · have w {μ : ℂ} {v} (s : δ.map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v) : (aeval δ r).map (Rat.cast : ℚ → ℂ) *ᵥ v = (0 : aux_sym_5046 D.n ℂ) *ᵥ v := by
      rw [aux_sym_2902.PolyMatrixNs23.ev s, zero_mulVec]; exact smul_eq_zero.2 (or_iff_not_imp_right.2 fun z => q _ (aux_sym_638 z s))
    rw [aux_sym_6929.aux_sym_4990.aux_lem_419]
    exact aux_eq_lem_15303 R (fun s u => w (d0 s u)) fun j => w (d1 j)
  · refine (Nat.eq_zero_or_pos _).elim (fun z => z.trans_le (Nat.zero_le _)) fun z => Nat.le_sub_one_of_lt ?_
    simpa using aux_sym_377 (minpoly.ne_zero_of_finite ℚ δ) bi fun o => by
      cases o with
      | none => exact aux_sym_638 (fun q => by simpa [q, (R.co _).2.1] using ((R.co ⟨0, z⟩).2.2 ⟨0, z⟩).1) (d0 _ (R.co ⟨0, z⟩).1)
      | some j => exact aux_sym_638 (R.aux_sym_3763 j).1 (d1 j)
end aux_sym_6671.aux_sym_2639.AuxNs4391
