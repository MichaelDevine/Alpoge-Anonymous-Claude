import Proofs.Submodule.TraceSubmoduleSubgroupEq
import Proofs.Matrix.MatrixSubmoduleSubgroupEq3
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEqZero2
import Proofs.NumberField.NumberFieldMvpolyTraceNeZero
import Proofs.Scheme.SchemeNumberFieldRingHom
import Proofs.General.AuxLemmas100
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldLe

namespace AuxNs4304

open SchemeGaloisNs AuxNs2092.K Height Module

def auxDef_9565 (b k : ℕ) : ℕ := 16 * k * auxDef_1742 b (16 * k) * k

def auxDef_6211 (b n k B : ℕ) : ℕ :=
  (((16 * k) ^ (2 * b) * B + 1) ^ auxDef_1742 b (16 * k)) ^ 2 *
    (aux_decl_888 B (auxDef_1742 b (16 * k) * aux_decl_888 B B) + 1) * n +
      (16 * k) ^ (2 * b) * B + auxDef_1742 b (16 * k) + aux_decl_888 B B * n + n

theorem aux_le_lem_9293 {g b N : ℕ} (N₀ : N ≠ 0) (h : g ≤ b) : auxDef_1742 g N ≤ auxDef_1742 b N :=
  Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _).trans
    (Nat.pow_le_pow_right (by positivity) h))

variable {K : AuxStruct297} [NumberField K]

theorem alg_hom_mem_of_ring_hom_complex_lem (e : aux_sym_4014 →+* ℂ) {z : ℂ} (hz : IsAlgebraic ℚ z)
    (h : ∀ σ : SchemeGaloisNs.aux_sym_34 (e '' K), σ.1 z = z) : z ∈ (e.comp (algebraMap K aux_sym_4014)).range := by
  obtain ⟨w, rfl⟩ := eq_of_ring_hom_complex_lem_75 e hz
  refine ⟨⟨w, AuxNs372.aux_mem_lem_2754 fun γ => ?_⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := aux_sym_2950.T.aux_lem_5192 e γ.1
  exact e.injective ((hσ w).symm.trans (h ⟨σ, by
    rintro _ ⟨x, hx, rfl⟩
    rw [hσ, γ.2 x hx]⟩))

theorem of_finrank_ring_hom_lem (i : K →+* ℂ) {H : ℕ} (hK : finrank ℚ K ≤ H) {x : K} (hx : logHeight₁ x ≤ H) :
    numberFieldListDef (3 ^ H) (listDef_27 ((3 ^ H * 3 ^ H) ^ 3 ^ H * 2 ^ 3 ^ H * (3 ^ H) ^ 3 ^ H) (3 ^ H + 1)) x := by
  have h3 : H ≤ 3 ^ H := (Nat.lt_pow_self (by norm_num)).le
  obtain ⟨l, hl, l₀, e⟩ := ne_zero_of_finrank_ring_hom_lem i (x := x) (hK.trans h3) (by
    rw [mulHeight₁_eq_mulHeight]
    exact aux_le_lem_8027 (logHeight₁_eq_logHeight x ▸ hx))
  refine ⟨hx.trans (Nat.cast_le.2 h3), l, hl, l₀, i.injective (((map_zero i).trans e.symm).trans ?_).symm⟩
  clear hl l₀ e
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem AuxNs4899.AuxNs151.le_of_finrank_ring_hom_lem_5 (frames : numberFieldRingHomComplexDef_13) (linear : AuxNs128) {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ}
    {g k b n B : ℕ} {F : AuxNs4899 A e g} {X : aux_sym_280 g k _ _} (cover : F.AuxNs151 X) (hg : g ≤ b)
    (hK : finrank ℚ K ≤ n) {c ω : ℂ} (c₀ : c ≠ 0) (h : X.AuxNs55 (auxDef_9565 g k) B ω)
    (low : ∀ b, X.AuxNs5471 (auxDef_9565 g k) B (c • X.aux_decl_183 b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (auxDef_9565 g k • x) = 0 → σ (c * X.aux_decl_183 b x) = c * X.aux_decl_183 b x) :
    AuxNs5695 (auxDef_6211 b n k B) (logHeight₁ · ≤ auxDef_6211 b n k B) A := by
  have k₀ := X.ne_zero
  have M₀ : auxDef_9565 g k ≠ 0 := by
    unfold auxDef_9565 auxDef_1742
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ := aux_sym_280.complex_le_lem_25 M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.aux_exists_lem_33
  obtain ⟨A', ch, iso, origin, points⟩ := aux_lem_5303 frames linear cover s model fun i => (hψ i).aux_sym_4310
  have zero : X.map (auxDef_9565 g k • 0) = 0 := by simp
  choose o ho using fun i => alg_hom_mem_of_ring_hom_complex_lem (K := K) e ((hψ i).low 0 zero).aux_lem_21 fun σ => by
    simpa using s.aux_sym_2455 σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := aux_le_lem_9293 (N := 16 * k) (by omega) hg
  have value (v : (Fin (auxDef_1742 g (16 * k)) → Fin m) → K) (y : Fin m → aux_sym_4014) :
      e (∑ μ, (v μ : aux_sym_4014) * ∏ j, y (μ j)) = ∑ μ, e.comp (algebraMap K aux_sym_4014) (v μ) * ∏ j, (e ∘ y) (μ j) := by simp
  refine AuxNs5695.aux_lem_7345 ⟨m, by unfold auxDef_6211; omega, auxDef_1742 g (16 * k),
    by unfold auxDef_6211; omega, ch, o, {v | (∀ x, ∑ μ, e.comp (algebraMap K aux_sym_4014) (v μ) * ∏ j, ψ (μ j) x = 0) ∧
      ∀ μ, logHeight₁ (v μ) ≤ auxDef_6211 b n k B}, origin _ (funext ho), fun i => ?_, fun _ aux_sym_6589 => aux_sym_6589.2,
    fun y => (points y).trans (and_congr_right fun y₀ => ⟨?_, fun hy => by_contra fun off => ?_⟩)⟩ iso
  · refine (AuxNs4488.aux_le_lem_4823 (ho i ▸ (hψ i).low 0 zero)).trans ?_
    have := Nat.mul_le_mul_left (aux_decl_888 B B) hK
    rw [← Nat.cast_mul, Nat.cast_le, auxDef_6211]
    omega
  · rintro ⟨z, a, hz⟩ v aux_sym_6589
    obtain ⟨P, hP⟩ := X.aux_sym_5808.aux_lem_29120
    obtain ⟨x, rfl⟩ := P.surjective z
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((value v y).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t), map_zero,
      ← Finset.mul_sum, aux_sym_6589.1, mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.aux_sym_3218 s (y := e ∘ y)
      (fun h0 => y₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun z a hz => off ⟨z, a, hz⟩
    obtain ⟨v, v₀, v₁, aux_sym_6589⟩ := s.finrank_card_ne_zero_of_number_field_lem M₀ dvd_rfl h hψ (e.comp (algebraMap K aux_sym_4014))
      (fun _ => alg_hom_mem_of_ring_hom_complex_lem e) hQ Q₀ Q₁
    refine v₁ ((value v y).symm.trans ((map_eq_zero e).2 (hy v ⟨v₀, fun μ => (aux_sym_6589 μ).trans (Nat.cast_le.2 ?_)⟩)))
    rw [Fintype.card_fin, auxDef_6211, add_assoc, add_assoc, add_assoc]
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
    · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
    · unfold aux_decl_888
      gcongr

attribute [local irreducible] Computable in
theorem computable_lem_392 {b k B : ℕ → ℕ} (hb : Computable b) (hk : Computable k) (hB : Computable B) :
    Computable fun n => auxDef_6211 (b n) n (k n) (B n) := by
  obtain ⟨r, hr, e⟩ : ∃ r : ℕ → ℕ, Computable r ∧ ∀ n, r n = auxDef_1742 (b n) (16 * k n) :=
    ⟨_, by unfold auxDef_1742; fun_prop, fun _ => rfl⟩
  obtain ⟨t, ht, e'⟩ : ∃ t : ℕ → ℕ, Computable t ∧ ∀ n, t n = aux_decl_888 (B n) (B n) :=
    ⟨_, by unfold aux_decl_888; fun_prop, fun _ => rfl⟩
  simp only [auxDef_6211, ← e, ← e']
  unfold aux_decl_888
  fun_prop

attribute [local irreducible] Computable in
theorem of_computable_lem_13 {β : ℕ → ℕ} (hβ : Computable β) (frames : numberFieldRingHomComplexDef_13) (linear : AuxNs128)
    (covers : AuxNs295 β) (aux_sym_6539 : complexComputableDef_3 β) : numberFieldFinrankComputableDef_7 β := by
  obtain ⟨k, hk, covers⟩ := covers
  obtain ⟨B, hB, aux_sym_6539⟩ := aux_sym_6539
  have h₁ : Computable fun n => auxDef_9565 (β n) (k n).factorial := by
    unfold auxDef_9565 auxDef_1742
    fun_prop
  have h₂ : Computable fun n => B n (auxDef_9565 (β n) (k n).factorial) := hB.comp .id h₁
  obtain ⟨H, hH, eq⟩ : ∃ H : ℕ → ℕ, Computable H ∧
      ∀ n, H n = auxDef_6211 (β n) n (k n).factorial (B n (auxDef_9565 (β n) (k n).factorial)) :=
    ⟨_, computable_lem_392 hβ (by fun_prop) h₂, fun _ => rfl⟩
  have h₃ : Computable fun n => 3 ^ H n := by fun_prop
  refine ⟨_, _, h₃, computable_lem_819.comp h₃, fun n K _ A d₁ d₂ hK good => ?_⟩
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : aux_sym_4014 →+* ℂ := (IsAlgClosed.lift : aux_sym_4014 →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((frames K).2 A e).1
  obtain ⟨X, cover⟩ := covers n K A e _ F d₁ d₂ hK good
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := aux_sym_6539 n (auxDef_9565 (β n) (k n).factorial) K A e _ F d₁ d₂ hK good _
    (auxDef_9565 (dim A) (k n).factorial) X (by unfold auxDef_9565 auxDef_1742; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (aux_le_lem_9293 (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  have h3 : H n ≤ 3 ^ H n := (Nat.lt_pow_self (by norm_num)).le
  have aux_sym_5172 {x : K} := of_finrank_ring_hom_lem (H := H n) (x := x) (e.comp (algebraMap K aux_sym_4014))
    (hK.1.trans (eq n ▸ Nat.le_add_left _ _))
  obtain ⟨m, hm, d, hd, ch, o, S, s₁, s₂, s₃, s₄⟩ := eq n ▸ cover.le_of_finrank_ring_hom_lem_5 frames linear d₂ hK.1 c₀ h low
  exact ⟨m, hm.trans h3, d, hd.trans h3, ch, o, S, s₁, fun i => aux_sym_5172 (s₂ i), fun Q hQ μ => aux_sym_5172 (s₃ Q hQ μ), s₄⟩

end AuxNs4304
