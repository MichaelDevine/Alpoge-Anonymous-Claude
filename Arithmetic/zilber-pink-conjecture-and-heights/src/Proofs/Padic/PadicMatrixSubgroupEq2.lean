import Proofs.MvPolynomial.MvpolyPolyTrace
import Proofs.Padic.PadicMatrixSubmodule9
import Proofs.MvPolynomial.MvpolyPolyMatrixLe27
import Proofs.MvPolynomial.MvpolyPolyRingHomExists2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.PadicMatrixNs3
open Matrix aux_sym_6671.E aux_sym_6671.E.AuxNs4262 aux_sym_6671.Z.AuxNs34 aux_sym_6671.L IsUltrametricDist PadicMatrixNs4 AuxNs1699 aux_sym_6671.aux_sym_2962.K
open W (aux_sym_816 auxDef_194)
open aux_sym_9078.F (aux_sym_10678 AuxNs249 AuxNs452 aux_sym_8323 aux_sym_223 auxDef_14139 dim)
variable {l : ℕ} [Fact l.Prime] {D : AuxStruct54} {M a b B : ℕ} {ε : aux_sym_5046 D.n ℚ_[l]} {n : ℕ} {A u v : aux_sym_5046 n ℚ_[l]} {s t : ℚ_[l]}

def ex (A : aux_sym_5046 n ℚ_[l]) (s : ℚ_[l]) : aux_sym_5046 n ℚ_[l] := IsNilpotent.exp (s • A)
theorem aux_lem_32162 (h : IsNilpotent A) (s t : ℚ_[l]) : ex A (s + t) = ex A s * ex A t := by
  rw [ex, add_smul]
  exact IsNilpotent.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t) (h.smul s) (h.smul t)
theorem aux_eq_lem_5043 : ex A 0 = 1 := by rw [ex, zero_smul, IsNilpotent.exp_zero]
theorem aux_eq_lem_14751 (h : IsNilpotent A) (e : s + t = 0) : ex A s * ex A t = 1 := by rw [← aux_lem_32162 h, e, aux_eq_lem_5043]
theorem aux_eq_lem_6110 (h : IsNilpotent A) (e : A * (A * u) = 0) : ex A s * u = u + s • (A * u) := by
  obtain ⟨k, h⟩ := h
  rw [ex, IsNilpotent.exp_eq_sum (k := k + 2) (by rw [smul_pow, pow_add A, h, zero_mul, smul_zero]), Finset.sum_mul, Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by
      rw [smul_pow, pow_succ A, pow_succ A, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc, e]; simp]
  simp [add_comm]
theorem aux_lem_7908 (h : IsNilpotent A) : ∃ c : ℕ, ∀ (b : ℕ) s, ‖s‖ ≤ (l : ℝ) ^ b → ‖ex A s‖ ≤ (l : ℝ) ^ (c * (b + 1)) := by
  obtain ⟨k, h⟩ := h
  obtain ⟨c, e⟩ := pow_unbounded_of_one_lt (∑ i ∈ Finset.range k, ‖(i.factorial : ℚ)⁻¹ • A ^ i‖) (aux_decl_269 (l := l))
  refine ⟨c + k, fun b s p => ?_⟩
  rw [ex, IsNilpotent.exp_eq_sum (k := k) (by rw [smul_pow, h, smul_zero])]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i m => ?_
  rw [smul_pow, smul_comm, norm_smul, norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) p i) ((Finset.single_le_sum (fun _ _ => norm_nonneg _) m).trans e.le)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ aux_decl_269.le (by nlinarith [Finset.mem_range.1 m, Nat.zero_le (c * b)])
theorem norm_le_lem_210 (h : IsNilpotent A) (z : A ≠ 0) : ∃ c : ℕ, ∀ s, ‖ex A s‖ ≤ 1 → ‖s‖ ≤ (l : ℝ) ^ c := by
  obtain ⟨k, p, q⟩ : ∃ k, A * A ^ k ≠ 0 ∧ A * (A * A ^ k) = 0 := by_contra fun c => by
    obtain ⟨k, h⟩ := h
    have : ∀ k, A * A ^ k ≠ 0 := fun k => k.rec (by simpa using z) fun k i e => c ⟨k, i, by rwa [pow_succ'] at e⟩
    exact this k (by rw [h, mul_zero])
  obtain ⟨c, e⟩ := pow_unbounded_of_one_lt (‖A ^ k‖ / ‖A * A ^ k‖) (aux_decl_269 (l := l))
  refine ⟨c, fun s m => le_trans ((le_div_iff₀ (norm_pos_iff.2 p)).2 ?_) e.le⟩
  rw [← norm_smul, ← sub_eq_iff_eq_add'.2 (aux_eq_lem_6110 h q), sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans (max_le ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) m)) (norm_neg _).le)
theorem norm_le_lem_160 (h : ‖u - 1‖ < 1) : ‖u‖ ≤ 1 := (aux_lem_8628 h).elim fun _ p => p.2.1
theorem aux_lem_12045 (h : ‖u - 1‖ < 1) (h' : ‖v - 1‖ < 1) : ‖u * v - 1‖ < 1 := by
  rw [show u * v - 1 = u * (v - 1) + (u - 1) by noncomm_ring]
  exact (norm_add_le_max _ _).trans_lt (max_lt (((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_le_lem_160 h))).trans_lt h') h)
theorem aux_lem_28899 (h : ‖u - 1‖ < 1) (e : u * v = 1) : ‖v - 1‖ < 1 := by
  obtain ⟨w, p, -, q⟩ := aux_lem_8628 h
  obtain rfl : w = v := by rw [← mul_one w, ← e, ← mul_assoc, mul_eq_one_comm.1 p, one_mul]
  rw [norm_sub_rev, show 1 - w = (u - 1) * w by rw [sub_mul, p, one_mul]]
  exact ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) q)).trans_lt h
variable (o : AuxNs149 D M ε) {A : aux_sym_5046 D.n ℚ_[l]} (h : IsNilpotent A)
def aux_sym_9017 (b B : ℕ) : Subgroup (matrixSubgroupNormDef o) where
  carrier := {g | ∃ s, (‖s‖ ≤ (l : ℝ) ^ b ∧ ‖s‖ ≤ (l : ℝ) ^ B) ∧ ∀ t, ‖t‖ ≤ (l : ℝ) ^ B → ‖ex A (-t) * Q o g * ex A (s + t) - 1‖ < 1}
  one_mem' := ⟨0, by simp, fun t _ => by rw [map_one, mul_one, aux_eq_lem_14751 h (by ring), sub_self, norm_zero]; exact one_pos⟩
  mul_mem' := fun {g g'} ⟨s, p, q⟩ ⟨s', p', q'⟩ => ⟨s' + s, ⟨(norm_add_le_max _ _).trans (max_le p'.1 p.1),
    (norm_add_le_max _ _).trans (max_le p'.2 p.2)⟩, fun t m => by
      have := aux_lem_12045 (q t m) (q' (s + t) ((norm_add_le_max _ _).trans (max_le p.2 m)))
      rwa [← mul_assoc, ← mul_assoc, mul_assoc _ (ex A (s + t)), aux_eq_lem_14751 h (by ring), mul_one, mul_assoc _ (Q o g), ← map_mul,
        ← add_assoc] at this⟩
  inv_mem' := fun {g} ⟨s, p, q⟩ => ⟨-s, by simpa using p, fun t m => aux_lem_28899 (q (-s + t) ((norm_add_le_max _ _).trans
    (max_le (by simpa using p.2) m))) (by
      rw [← mul_assoc, ← mul_assoc, mul_assoc _ (ex A (s + _)), aux_eq_lem_14751 h (by ring), mul_one, mul_assoc _ (Q o g), ← map_mul,
        mul_inv_cancel, map_one, mul_one, aux_eq_lem_14751 h (by ring)])⟩
theorem norm_le_lem_66 {g : matrixSubgroupNormDef o} (m : g ∈ aux_sym_9017 o h b B) : ∃ s, ‖s‖ ≤ (l : ℝ) ^ b ∧ ‖s‖ ≤ (l : ℝ) ^ B ∧ ‖Q o g * ex A s - 1‖ < 1 :=
  m.imp fun s p => ⟨p.1.1, p.1.2, by simpa [aux_eq_lem_5043] using p.2 0 (by simp)⟩
theorem aux_decl_413 (aux_sym_6198 : auxDef_6171) (c : AuxStruct65 D) (M0 : 0 < M) {Z : aux_sym_3583 D.n ℚ_[l]} (z : ε *ᵥ Z = Z) (h : IsNilpotent (ad D.L ℚ_[l] Z)) (z0 : Z ≠ 0) :
    ∃ c : ℕ, ∀ b B, b + c ≤ B → ∃ α : Fin (l ^ b) → matrixSubgroupNormDef o, (∀ j, α j ∈ aux_sym_9017 o h (b + c) B) ∧
      ∀ j j', α j * (α j')⁻¹ ∈ AuxStruct292 o 1 → j = j' := by
  obtain ⟨c₀, e₀⟩ := aux_lem_7908 h
  obtain ⟨c₁, e₁⟩ := norm_le_lem_210 h fun e => z0 (aux_injective_lem_139 D.mem (e.trans (map_zero (aux_sym_5248 D.L ℚ_[l])).symm))
  have p0 := zero_lt_one.trans (aux_decl_269 (l := l))
  have aux_sym_5270 : ad D.L ℚ_[l] Z * (1 - ε) = 0 := ext_iff_mulVec.2 fun x => by
    rw [mul_sub, mul_one, ← o.pl.1.2.1, sub_mulVec, ← mulVec_mulVec, aux_eq_lem_10312, mulVec_neg, mulVec_mulVec, o.pl.1.2.1, ← mulVec_mulVec, z,
      sub_self, zero_mulVec]
  have aux_sym_5336 : ∀ s, ex (ad D.L ℚ_[l] Z) s * (1 - ε) = 1 - ε := fun s => by rw [aux_eq_lem_6110 h (by rw [aux_sym_5270, mul_zero]), aux_sym_5270, smul_zero, add_zero]
  have aux_sym_5555 : ∀ B s, ‖s‖ ≤ (l : ℝ) ^ B → ∃ g : matrixSubgroupNormDef o, ∀ t, ‖t‖ ≤ (l : ℝ) ^ B →
      ‖ex (ad D.L ℚ_[l] Z) (-t) * Q o g * ex (ad D.L ℚ_[l] Z) (s + t) - 1‖ < 1 := fun B s p => by
    obtain ⟨R, aux_sym_6612, hR⟩ : ∃ R > 0, ∀ s, ‖s‖ ≤ (l : ℝ) ^ B → ‖ex (ad D.L ℚ_[l] Z) s‖ ≤ R := ⟨_, by positivity, e₀ B⟩
    have e : ad D.L ℚ_[l] (-s • Z) = -s • ad D.L ℚ_[l] Z := map_smul (aux_sym_5248 D.L ℚ_[l]) _ _
    obtain ⟨α, m, q⟩ := aux_sym_6198 D l M (-s • Z) c M0 o.aux_sym_1175 (e ▸ h.smul _) (2 * R * R)⁻¹ (by positivity)
    rw [e] at q
    have k : ∀ t, ‖t‖ ≤ (l : ℝ) ^ B → ‖ex (ad D.L ℚ_[l] Z) (-t) * aux_decl_38 ℚ_[l] α * ex (ad D.L ℚ_[l] Z) (s + t) - 1‖ < 1 := fun t x => by
      rw [← aux_eq_lem_14751 h (show -t + -s + (s + t) = 0 by ring), aux_lem_32162 h (-t), ← sub_mul, ← mul_sub]
      refine (norm_mul₃_le.trans (mul_le_mul (mul_le_mul (hR _ (by rwa [norm_neg])) ((aux_sym_580 (by positivity)).2 q).le (norm_nonneg _) aux_sym_6612.le)
        (hR _ ((norm_add_le_max _ _).trans (max_le p x))) (norm_nonneg _) (by positivity))).trans_lt ?_
      field_simp; norm_num
    have i : aux_decl_38 ℚ_[l] α * aux_decl_38 ℚ_[l] α⁻¹ = 1 := by rw [← map_mul, mul_nonsing_inv _ (det_lem_54 (aux_lem_33483 m)), map_one]
    have y := k 0 (by simp)
    have y' := k (-s) (by rwa [norm_neg])
    rw [neg_zero, aux_eq_lem_5043, one_mul, add_zero] at y
    rw [neg_neg, add_neg_cancel, aux_eq_lem_5043, mul_one] at y'
    replace y' := aux_lem_28899 y' (v := aux_decl_38 ℚ_[l] α⁻¹ * ex (ad D.L ℚ_[l] Z) (-s)) (by
      rw [← mul_assoc, mul_assoc _ _ (aux_decl_38 _ α⁻¹), i, mul_one, aux_eq_lem_14751 h (by ring)])
    obtain ⟨g, rfl⟩ := mk o ((norm_iff_lem_10 o.pl).2 ⟨m, by
      rw [o.aux_sym_1126 m, ← aux_sym_5336 s, ← mul_assoc]; exact (norm_mul_le _ _).trans (mul_le_one₀ (norm_le_lem_160 y) (norm_nonneg _) (aux_sym_6887 o.pl)), by
      rw [o.aux_sym_1126 (aux_lem_7243 m), ← aux_sym_5336 (-s), ← mul_assoc]; exact (norm_mul_le _ _).trans (mul_le_one₀ (norm_le_lem_160 y') (norm_nonneg _) (aux_sym_6887 o.pl))⟩)
    exact ⟨g, k⟩
  refine ⟨c₁, fun b B e => ?_⟩
  have nz : ∀ z : ℤ, ‖(z : ℚ_[l]) / l ^ (b + c₁)‖ = ‖(z : ℚ_[l])‖ * l ^ (b + c₁) := fun z => by
    rw [norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
  have n1 : ∀ z : ℤ, ‖(z : ℚ_[l]) / l ^ (b + c₁)‖ ≤ l ^ (b + c₁) := fun z =>
    (nz z).trans_le (mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one z))
  choose g hg using fun j : Fin (l ^ b) => aux_sym_5555 B _ ((n1 j).trans (pow_le_pow_right₀ aux_decl_269.le e))
  refine ⟨g, fun j => ⟨_, ⟨n1 j, (n1 j).trans (pow_le_pow_right₀ aux_decl_269.le e)⟩, hg j⟩, fun j j' m => ?_⟩
  have y := hg j 0 (by simp)
  have y' := hg j' 0 (by simp)
  rw [neg_zero, aux_eq_lem_5043, one_mul, add_zero] at y y'
  have := e₁ (-(((j : ℤ) : ℚ_[l]) / l ^ (b + c₁)) + ((j' : ℤ) : ℚ_[l]) / l ^ (b + c₁)) (by
    have := norm_le_lem_160 (aux_lem_12045 (aux_lem_12045 (aux_lem_28899 y (v := ex _ (-_) * Q o (g j)⁻¹) (by
      rw [← mul_assoc, mul_assoc (Q o _), aux_eq_lem_14751 h (add_neg_cancel _), mul_one, ← map_mul, mul_inv_cancel, map_one]))
      ((norm_iff_lem_35.1 m).trans_lt (inv_lt_one_of_one_lt₀ (by simpa using aux_decl_269 (l := l))))) y')
    rwa [mul_assoc _ (Q o (g j)⁻¹), ← map_mul, inv_mul_cancel_left, ← mul_assoc, mul_assoc _ (Q o (g j')⁻¹), ← map_mul,
      inv_mul_cancel, map_one, mul_one, ← aux_lem_32162 h] at this)
  rw [neg_add_eq_sub, ← sub_div, ← Int.cast_sub, nz, pow_add, ← mul_assoc, mul_le_iff_le_one_left (by positivity),
    ← le_div_iff₀ (by positivity), one_div, ← inv_pow, ← Padic.norm_p (p := l)] at this
  have := Int.eq_zero_of_abs_lt_dvd (aux_sym_3308 this) (by
    have := j.2; have := j'.2
    rw [← Nat.cast_pow, abs_lt]; omega)
  omega
theorem aux_sym_8097 (cn : aux_sym_10665.auxDef_10560) (ch : aux_sym_298.auxDef_11976) (aux_sym_10261 : auxDef_369) (al : auxDef_9491) (n1 : aux_sym_10678) (aux_sym_6806 : aux_sym_8323) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M * l) :
    ∃ T : aux_sym_6157 (matrixSubgroupNormDef o) (aux_sym_3583 D.n ℝ), T.Ω = D.X ∧ T.aux_sym_5109 = aux_sym_5109 o ∧ ∀ a, T.Γ a = AuxStruct292 o (a + 1) ∧ T.F a = aux_sym_98 D (D.aux_sym_5807 (M * l ^ (a + 1))) ∧
      T.aux_sym_8288 a T.Ω ∧ T.aux_sym_3558 a T.Ω = W.aux_decl_190 D := by
  obtain ⟨c, -⟩ := ch D
  have m0 : ∀ a, 0 < M * l ^ (a + 1) := fun a => Nat.mul_pos M0 (pow_pos aux_sym_17 _)
  have aux_sym_9946 : ∀ a, 3 ∣ M * l ^ (a + 1) := fun a => aux_sym_7414.trans (mul_dvd_mul_left _ (dvd_pow_self _ a.succ_ne_zero))
  choose r θ 𝒯 b using fun a => aux_sym_10261 D _ (m0 a) (aux_sym_9946 a)
  choose k G using fun a => aux_sym_8648.exists_of_complex_lem_8 (b a)
  have e : ∀ (g : matrixSubgroupNormDef o) γ, aux_sym_5088 γ = g.1.1 → (∀ x, g • x = aux_sym_47 γ x) ∧ (aux_sym_4062 g.1.1).map Complex.ofReal = γ.1.map Int.cast := fun g γ p =>
    ⟨fun x => (congrArg (aux_sym_816 · x) p).symm.trans (aux_eq_lem_7574 γ x), p ▸ Matrix.ext fun _ _ => by simp [aux_sym_4062, aux_sym_5088]⟩
  have F : ∀ a, aux_sym_5196 D.X (fun g : matrixSubgroupNormDef o => D.aux_sym_9256 ((aux_sym_4062 g.1.1).map Complex.ofReal)) (aux_sym_10665.P.aux_sym_10006 D) (AuxStruct292 o a) = aux_sym_98 D (D.aux_sym_5807 (M * l ^ a)) := fun a =>
    funext fun k => Set.ext fun f => and_congr_right fun _ => ⟨fun p γ m x q => by
      obtain ⟨g, u, v⟩ := aux_eq_lem_8899 (o := o) m
      rw [← (e g γ v.symm).1, ← (e g γ v.symm).2]; exact p g u x q, fun p g m x q => by
      obtain ⟨γ, u, v⟩ := aux_iff_lem_1454.1 m
      beta_reduce; rw [(e g γ v).1, (e g γ v).2]; exact p γ u x q⟩
  refine ⟨⟨D.X, fun a => AuxStruct292 o (a + 1), aux_sym_5109 o, _, aux_sym_10665.P.aux_sym_10006 D, r, θ, 𝒯, k, fun g x => aux_sym_5080 (aux_sym_369 g), fun g h x m =>
    (aux_sym_7843 cn (aux_lem_963 (aux_sym_369 h)) m).imp_right fun p => Eq.trans ?_ (p _), fun a b e g m => ?_, fun _ _ => aux_mem_lem_318, fun _ _ => aux_mem_lem_1039,
    fun _ _ _ p _ => aux_mem_lem_1846 p, aux_lem_13436, fun r a b e g p _ => aux_mem_lem_2418 (by omega) p, fun r a => finset_mem_lem_11 r _, fun g m x p q => ?_,
    fun g k f => aux_mem_lem_2018 cn aux_lem_25823 aux_lem_31058 c (aux_lem_963 (aux_sym_369 g)), fun a => (F _).symm ▸ G a, fun a x p y q u => ?_, n1, aux_sym_6806⟩,
    rfl, rfl, fun a => ⟨rfl, F _, ?_⟩⟩
  · exact congrArg (D.aux_sym_9256 · x) ((congrArg (Matrix.map · Complex.ofReal) (aux_eq_lem_15563 _ _)).trans (Matrix.map_mul (f := Complex.ofRealHom)))
  · simpa using aux_mem_lem_2418 (a := a + 1) (by omega) (aux_mem_lem_318 (one_mem (AuxStruct292 o 0))) m
  · obtain ⟨γ, u, v⟩ := aux_iff_lem_1454.1 m
    rw [aux_sym_8648.aux_eq_lem_6913 (aux_sym_10111 (aux_sym_9946 0) u) (one_mem _) p (by rw [← (e g γ v).1, q, aux_sym_10665.P.aux_sym_324])] at v
    exact Subtype.ext (Units.ext (v.symm.trans aux_eq_lem_9070))
  · obtain ⟨γ, v, w⟩ := ((b a).sep x p y q).1 u
    obtain ⟨g, s, t⟩ := aux_eq_lem_8899 (o := o) v
    exact ⟨g, s, w.trans ((e g γ t.symm).1 x).symm⟩
  · have t := al D _ _ _ _ (m0 a) (aux_sym_9946 a) (b a) ⊤ D.y₀ ⟨aux_sym_10665.P.aux_sym_4150, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩
    rwa [show aux_sym_1032 (D.aux_sym_5807 _) (D.aux_sym_179 ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact aux_sym_3705 g n.1)
      fun y n => aux_sym_8648.aux_mem_lem_2483 ⟨n, aux_lem_29828⟩, AuxStruct54.aux_sym_5355, inf_eq_right.2 fun _ _ => aux_lem_29828] at t
theorem aux_eq_lem_9217 (W : Set (aux_sym_3583 D.n ℝ)) : aux_sym_6407 (AuxStruct292 o a) W = aux_sym_1032 (D.aux_sym_5807 (M * l ^ a)) W := Set.ext fun _ =>
  ⟨fun ⟨g, m, x, p, e⟩ => let ⟨γ, u, v⟩ := aux_iff_lem_1454.1 m; ⟨γ, u, x, p, e.trans ((congrArg (aux_sym_816 · x) v).symm.trans (aux_eq_lem_7574 γ x))⟩,
    fun ⟨γ, m, x, p, e⟩ => let ⟨g, u, v⟩ := aux_eq_lem_8899 (o := o) m; ⟨g, u, x, p, e.trans ((congrArg (aux_sym_816 · x) v).trans (aux_eq_lem_7574 γ x)).symm⟩⟩

theorem aux_sym_10622 (cn : aux_sym_10665.auxDef_10560) (ch : aux_sym_298.auxDef_11976) (aux_sym_10261 : auxDef_369) (al : auxDef_9491) (n1 : aux_sym_10678) (aux_sym_5336 : AuxNs249) (aux_sym_5555 : AuxNs452) (aux_sym_6806 : aux_sym_8323) (sp : aux_sym_2902.auxDef_11408) (aux_sym_6198 : auxDef_6171)
    (ul : E7.primeCoprimeDef_9) (aux_sym_490 : auxDef_8517) (aux_sym_7403 : sumDef_188) (bdd : auxDef_691) : complexDef_444 := by
  intro D l _ M ε aux_sym_2891 aux_sym_7414 co aux_sym_2765 pl Z w r z Δ E hx aux_sym_7014 z0 h
  have o : AuxNs149 D M ε := ⟨co, pl, ul D l M Fact.out aux_sym_7414 co⟩
  have aux_sym_1247 := (Fact.out : l.Prime).two_le
  obtain ⟨T, t1, t2, aux_sym_9222⟩ := aux_sym_8097 o cn ch aux_sym_10261 al n1 aux_sym_6806 (by omega) aux_sym_2765
  obtain ⟨c, fx⟩ := PadicMatrixNs4.aux_decl_371 (o := o) hx
  obtain ⟨S, hS⟩ := T.fin c 0
  obtain ⟨c₀, e₀⟩ := aux_lem_7908 h
  obtain ⟨c₁, e₁⟩ := aux_decl_413 o aux_sym_6198 (aux_sym_6833 sp aux_sym_2891) (by omega) aux_sym_7014 h z0
  have m0 : ∀ a, 0 < M * l ^ (a + 1) := fun a => by positivity
  have aux_sym_2616 : ∀ k f, D.AuxStruct153 3 k f → f ∈ T.F 0 k := fun k f p => (aux_sym_9222 0).2.1 ▸ aux_sym_8648.aux_subset_lem_152 (aux_sym_10111 (by simpa using aux_sym_2765)) p
  have aux_sym_6643 := E.pos.2.2.2.1
  have aux_sym_10992 : aux_sym_10992 T z w := ⟨aux_sym_6643, fun i => aux_sym_2616 _ _ (E.aux_sym_4243 i), fun y n => Function.ne_iff.1 fun e : z y = 0 => (E.aux_sym_722 y (t1 ▸ n)).elim
    fun a h => h.1 (by rw [e, dotProduct_zero]), fun a k f p => by
      rw [(aux_sym_9222 a).2.1] at p
      exact t1 ▸ (E.int _ k f (m0 a) p).imp fun P u => ⟨u.1, fun m => (u.2.1 m).1, u.2.2⟩,
    fun _ _ _ _ _ _ _ _ _ _ G i v w a _ b c => AuxNs222.aux_sym_5100 G i v w a b c, aux_sym_5336, aux_sym_5555⟩
  have aux_sym_8367 : ∀ a W, T.aux_sym_8288 a W → aux_sym_8288 D (M * l ^ (a + 1)) W := fun a W s => by
    have : ∀ Y, aux_sym_9078.F.aux_sym_223 D.X {f | ∃ k, D.AuxStruct153 (M * l ^ (a + 1)) k f} Y ↔ T.aux_sym_995 a Y := fun Y => by
      rw [aux_sym_6157.aux_sym_9434, aux_sym_8648.aux_iff_lem_658, (aux_sym_9222 a).2.1, t1]
      exact and_congr_right fun _ => forall₃_congr fun _ _ _ => ⟨fun ⟨f, ⟨k, p⟩, q⟩ => ⟨k, f, p, q⟩, fun ⟨k, f, p, q⟩ => ⟨f, ⟨k, p⟩, q⟩⟩
    exact ⟨(this _).2 s.1, s.2.1, fun Y Y' p q => s.2.2 Y Y' ((this _).1 p) ((this _).1 q)⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * S.card * ((W.aux_decl_190 D).factorial * (2 * w + 1) ^ W.aux_decl_190 D) * Δ * M ^ D.n ^ 2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = K + (4 * c₀ + 1) * D.n ^ 2 + W.aux_decl_190 D ^ 2 + c₁ + 1 := ⟨_, rfl⟩
  refine ⟨(l + (1 + 2 * w)) * C ^ (W.aux_decl_190 D + 1), fun y v f B gy hf ⟨x, x1, aux_sym_9368⟩ aux_sym_7754 => ?_⟩
  obtain ⟨m, m1, aux_sym_1112, aux_sym_9946⟩ : ∃ m, 0 < m ∧ (v + w) * w + 1 < l ^ m ∧ l ^ m ≤ (v + 2) ^ (l + (1 + 2 * w)) := by
    refine ⟨_, Nat.succ_pos _, Nat.lt_pow_succ_log_self aux_sym_1247 _, ?_⟩
    have p : ∀ k, k + 1 ≤ (v + 2) ^ k := fun k => Nat.lt_pow_self (by omega)
    rw [Nat.pow_succ', pow_add, pow_add, pow_one, two_mul, pow_add]
    exact Nat.mul_le_mul (by linarith [p l]) ((Nat.pow_log_le_self _ (by omega)).trans (le_trans (by nlinarith [Nat.zero_le (v * w * w)])
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (p w) (p w)))))
  rw [pow_mul]
  refine le_trans ?_ (Nat.pow_le_pow_left aux_sym_9946 _)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right aux_sym_17 (not_lt.1 fun lt => ?_)
  have aux_sym_1403 : Monotone fun i => m * C ^ i := fun _ _ e => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) e)
  obtain ⟨j, aux_sym_3336⟩ := aux_sym_10992.ne x (t1 ▸ x1)
  obtain ⟨i, id, H⟩ := card_le_of_subgroup_complex_lem aux_sym_10992 (t2 ▸ fx) hS aux_sym_490 (d := W.aux_decl_190 D) (Δ := fun a => Δ * (M * l ^ (a + 1)) ^ D.n ^ 2) (ℓ := fun i => c₀ * (m * C ^ i + 1))
    (U := fun i => aux_sym_9017 o h (m * C ^ i) B) (y := y) (fun a R d C Y e δ => aux_sym_8648.aux_sym_175 aux_sym_7403 (T.aux_sym_5355 a) R)
    (fun a => ⟨(aux_sym_9222 a).2.2.1, (aux_sym_9222 a).2.2.2, fun k f p => by_contra fun n => by
      rw [(aux_sym_9222 a).2.1] at p
      rw [t1] at n
      exact (E.dim _ k _ f (m0 a) p (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
        (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt
        (Nat.lt_succ_self _)⟩)
    (fun a b e g p => p.imp fun s q => ⟨⟨q.1.1.trans (pow_le_pow_right₀ aux_decl_269.le (aux_sym_1403 e)), q.1.2⟩, q.2⟩) (fun i g p => by
      have k : ∀ g ∈ aux_sym_9017 o h (m * C ^ i) B, ‖Q o g‖ ≤ (l : ℝ) ^ (c₀ * (m * C ^ i + 1)) := fun g p => by
        obtain ⟨s, u, -, t⟩ := norm_le_lem_66 o h p
        rw [← mul_one (Q o g), ← aux_eq_lem_14751 h (add_neg_cancel s), ← mul_assoc]
        exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_le_lem_160 t)).trans (e₀ _ _ (by rwa [norm_neg])))
      exact t2 ▸ ⟨k g p, k _ (inv_mem p)⟩)
    ((T.aux_sym_5355 0).aux_sym_8744.mul _ _ _ (aux_sym_2616 _ _ hf) _ (aux_sym_10992.aux_sym_4243 j)) (by omega) ⟨x, t1 ▸ x1, mul_ne_zero aux_sym_9368 aux_sym_3336⟩ (t1 ▸ gy.1) (fun g p =>
      let ⟨s, _, u, t⟩ := norm_le_lem_66 o h p; mul_eq_zero_of_left (aux_sym_7754 s _ g.2.1 u ((aux_sym_580 one_pos).1 t)) _) fun g a W s p n => by
      obtain ⟨r, q⟩ := (aux_iff_lem_1211 (o := o)).1 (bdd D l M ε aux_sym_2891 aux_sym_7414 co aux_sym_2765 pl _ a W (aux_lem_4658 g gy) (aux_sym_8367 a W s) p (t1 ▸ n))
      refine ⟨r, fun α N B e s' u u' t => t2 ▸ q α ⟨N - a, B, ?_, ?_, Set.image_subset_iff.2 t⟩⟩
      · rw [show a + 1 + (N - a) = N + 1 by omega]; exact aux_sym_8367 N B s'
      · rw [← aux_eq_lem_9217 o, ← (aux_sym_9222 a).1]
        exact Set.Subset.antisymm ((aux_lem_18765 le_rfl (u.trans aux_subset_lem_204)).trans (aux_sym_6157.aux_subset_lem_97 s.1)) u'
  obtain ⟨b, hb⟩ : ∃ b, b = m * C ^ i := ⟨_, rfl⟩
  have aux_sym_8407 : m ≤ b := hb ▸ Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  obtain ⟨b', e⟩ : ∃ b', b * C = (K + (2 * (c₀ * (b + 1)) + 1) * D.n ^ 2 + m * W.aux_decl_190 D ^ 2 + b') + c₁ := by
    obtain ⟨b', e⟩ := Nat.exists_eq_add_of_le (show K + (2 * (c₀ * (b + 1)) + 1) * D.n ^ 2 + m * W.aux_decl_190 D ^ 2 + c₁ ≤ b * C by
      have := Nat.mul_le_mul_right (D.n ^ 2) (show 2 * (c₀ * (b + 1)) + 1 ≤ b * (4 * c₀ + 1) by nlinarith)
      have := Nat.mul_le_mul_right (W.aux_decl_190 D ^ 2) aux_sym_8407
      have := Nat.le_mul_of_pos_left (K + c₁) (show 0 < b by omega)
      rw [hC]; nlinarith)
    exact ⟨b', by omega⟩
  have e' : m * C ^ (i + 1) = b * C := by rw [hb, pow_succ, mul_assoc]
  obtain ⟨α, a1, a2⟩ := e₁ _ B ((e'.trans e).ge.trans ((aux_sym_1403 (Nat.succ_le_succ id)).trans lt.le))
  refine (H _ α (by rwa [e', e]) (by rwa [(aux_sym_9222 0).1])).not_gt ?_
  calc _ = K * l ^ ((2 * (c₀ * (b + 1)) + 1) * D.n ^ 2) * ((v + w) * w + 1) ^ W.aux_decl_190 D ^ 2 := by rw [hK, ← hb, mul_pow, pow_mul]; ring
    _ < l ^ K * l ^ ((2 * (c₀ * (b + 1)) + 1) * D.n ^ 2) * (l ^ m) ^ W.aux_decl_190 D ^ 2 := Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self aux_sym_1247) (by positivity)) (Nat.pow_le_pow_left aux_sym_1112.le _) (by positivity)
    _ ≤ _ := by rw [← pow_mul, ← pow_add, ← pow_add]; exact Nat.pow_le_pow_right aux_sym_17 (Nat.le_add_right _ _)

end aux_sym_6671.aux_sym_2639.PadicMatrixNs3
