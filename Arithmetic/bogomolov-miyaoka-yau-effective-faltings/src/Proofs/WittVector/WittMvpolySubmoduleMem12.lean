import Proofs.NumberField.NumberFieldPlaceMvpolyMem5
import Proofs.WittVector.WittMvpolyAlgHomEq3
import Proofs.MvPolynomial.MvpolyFinsuppEq
import Proofs.WittVector.WittMvpolyRingHomEq9
import Proofs.WittVector.WittMvpolyPrimeEq4
import Proofs.MvPolynomial.Mvpoly13

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42

namespace AuxNs5262

theorem aux_lem_3324 {A Φ Ψ : Type} [CommRing A] [Fintype Φ] (use : Φ → Finset Ψ) (u M m a₀ P r₀ : A)
    (y B Λ s T : Φ → A) (Y C μ R r₁ r₂ : Φ → Ψ → A)
    (h₀ : r₀ = M * ∑ f, y f * Λ f - a₀ * u - ∑ f, B f * Λ f)
    (h₁ : ∀ f, ∀ ψ ∈ use f, r₁ f ψ = (1 + m * u) * Y f ψ - y f * μ f ψ)
    (h₂ : ∀ f, ∀ ψ ∈ use f, r₂ f ψ = B f * μ f ψ - C f ψ * u)
    (hT : ∀ f, T f = ∑ ψ ∈ use f, μ f ψ * R f ψ) (hs : ∀ f, s f = Λ f * P - T f) :
    M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ =
      u * (a₀ * P + ∑ f, ∑ ψ ∈ use f, C f ψ * R f ψ - m * M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ) +
        (r₀ * P + ∑ f, ∑ ψ ∈ use f, r₂ f ψ * R f ψ + ∑ f, ∑ ψ ∈ use f, r₁ f ψ * (M * R f ψ) +
          ∑ f, (B f - M * y f) * s f) := by
  have e₂ : ∑ f, ∑ ψ ∈ use f, r₂ f ψ * R f ψ =
      ∑ f, B f * T f - u * ∑ f, ∑ ψ ∈ use f, C f ψ * R f ψ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ψ hψ => by rw [h₂ f ψ hψ]; ring
  have e₀ : ∑ f, ∑ ψ ∈ use f, r₁ f ψ * (M * R f ψ) = M * ∑ f, ∑ ψ ∈ use f, r₁ f ψ * R f ψ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ψ _ => by ring
  have e₁ : ∑ f, ∑ ψ ∈ use f, r₁ f ψ * R f ψ =
      (1 + m * u) * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ - ∑ f, y f * T f := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ψ hψ => by rw [h₁ f ψ hψ]; ring
  have e₃ : ∑ f, (B f - M * y f) * s f =
      (∑ f, B f * Λ f) * P - ∑ f, B f * T f - M * ((∑ f, y f * Λ f) * P) + M * ∑ f, y f * T f := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ => by rw [hs f]; ring
  rw [e₀, e₁, e₂, e₃, h₀]
  ring

theorem aux_lem_233 {K A Ψ : Type} [Field K] [CommRing A] [Algebra K A] (s : Finset Ψ) (a : Ψ → A)
    (S : Ψ → Submodule K A) (x : A) (hx : x ∈ ⨆ ψ ∈ s, Submodule.span K {a ψ} * S ψ) :
    ∃ R : Ψ → A, (∀ ψ ∈ s, R ψ ∈ S ψ) ∧ ∑ ψ ∈ s, a ψ * R ψ = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hx
    exact ⟨0, by simp, by simp [hx]⟩
  | insert b s hb ih =>
    rw [Finset.iSup_insert, Submodule.mem_sup] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
    obtain ⟨R, hR, rfl⟩ := ih z hz
    refine ⟨Function.update R b c, fun ψ hψ => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hψ with rfl | h
      · simpa using hc
      · rw [Function.update_of_ne (by rintro rfl; exact hb h)]
        exact hR ψ h
    · rw [Finset.sum_insert hb, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun ψ h => by rw [Function.update_of_ne (by rintro rfl; exact hb h)]

theorem eq_of_mvpoly_ring_hom_lem_61 {σ S : Type} [CommRing S] {f g : MvPolynomial σ ℤ →+* S} (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun a => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) a) h

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem aux_lem_25201 (hn : 0 < n) {ι : Type} (l : ι) :
    aux_sym_2528 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) (X l) = X (σ := aux_sym_384 (fun _ : ι => n)) ⟨(l, 0), hn⟩ ^ p ^ (n - 1) := by
  rw [aux_sym_2528, aeval_X]
  simp only [aux_sym_3790, WittVector.coeff_mk, dif_pos hn]

theorem finsupp_eq_lem_4 (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (v : aux_sym_384 (fun _ : ι => n)) (aux_sym_6589 : v.1.2 = 0) :
    aux_sym_377 p ω (Finsupp.single v (p ^ (n - 1))) = ω v.1.1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [aux_sym_377, Finsupp.weight_apply]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [aux_sym_3308, nsmul_eq_mul, Nat.cast_pow, aux_sym_6589, zero_add, Nat.add_sub_cancel]
  field_simp
  ring

theorem aux_mem_lem_2213 (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (l : ι) :
    aux_sym_2528 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) (X l) ∈ submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) ω (ω l) := by
  classical
  let v : aux_sym_384 (fun _ : ι => n) := ⟨(l, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n)).support =
      {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  rw [aux_lem_25201 hn]
  refine (aux_sym_6919 (p := p)).2 fun a ha => ?_
  change a ∈ (X v ^ p ^ (n - 1) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n)).support at ha
  rw [hsupp, Finset.mem_singleton] at ha
  subst ha
  exact (finsupp_eq_lem_4 hn ω _ rfl).le

theorem aux_sym_6652 {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : AuxNs1114 p n ι}
    (hQ : Q ∈ submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) ω γ) : Q ∈ submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) ω γ' :=
  (aux_sym_6919 (p := p)).2 fun a ha => ((aux_sym_6919 (p := p)).1 hQ a ha).trans h

theorem aux_eq_lem_243 {ι Φ Ψ : Type} :
    aux_sym_383 p n (ι := ι) (Φ := Φ) (Ψ := Ψ) = algHomDef_104 (aux_sym_1256.aux_sym_7932 p) n Sum.inl := by
  refine algHom_ext fun v => ?_
  rw [aux_sym_383, aux_lem_23598, algHomDef_104]
  simp only [aux_sym_3790, WittVector.coeff_mk, dif_pos v.2]
  symm
  exact rename_X _ _

theorem eq_of_mvpoly_lem_7 {ι Φ Ψ : Type} (f : MvPolynomial ι ℤ) :
    aux_sym_383 p n (Φ := Φ) (Ψ := Ψ) (aux_sym_9980 p n f) = aux_sym_9980 p n (rename Sum.inl f) := by
  have h : (aux_sym_383 p n (Φ := Φ) (Ψ := Ψ)).toRingHom.comp
        ((aux_sym_2528 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)).toRingHom.comp (map (Int.castRingHom _))) =
      ((aux_sym_2528 p (fun _ : Ext ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p)).toRingHom.comp (map (Int.castRingHom _))).comp
        (rename Sum.inl).toRingHom := by
    refine eq_of_mvpoly_ring_hom_lem_61 fun l => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_X, rename_X]
    rw [aux_eq_lem_243]
    exact aux_lem_4861 p _ _ _ n Sum.inl l
  exact RingHom.congr_fun h f

theorem witt_eval_eq_of_mvpoly_lem_5 {ι : Type} (f : MvPolynomial ι ℤ) :
    symbol p n f = eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p))
      (map (Int.castRingHom (AuxNs265 p)) f) := by
  rw [symbol, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

theorem coeff_eq_of_mvpoly_lem_80 {ι : Type} (f : MvPolynomial ι ℤ) :
    aux_sym_9980 p n f = (symbol p n f).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (aux_sym_1256.aux_sym_7932 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  haveI : CharP (AuxNs1114 p n ι) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  haveI : ExpChar (AuxNs1114 p n ι) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (aux_sym_2528 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)).toRingHom.comp (map (Int.castRingHom _)) =
      (iterateFrobenius (AuxNs1114 p n ι) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (Int.castRingHom _) (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)))) := by
    refine eq_of_mvpoly_ring_hom_lem_61 fun l => ?_
    simp [aux_sym_2528, iterateFrobenius_def, WittVector.constantCoeff_apply]
  have := RingHom.congr_fun h f
  simp only [RingHom.comp_apply, iterateFrobenius_def, WittVector.constantCoeff_apply, coe_eval₂Hom] at this
  exact this

theorem mem_of_mvpoly_lem_87 (hn : 0 < n) {ι κ : Type} (k : ℕ) (hk : 1 ≤ k) (r : κ → MvPolynomial ι ℤ) (j : κ) :
    aux_sym_9980 p n (r j) ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (fun i => symbol p n (r i)) := by
  classical
  let v : aux_sym_384 (fun _ : κ => n) := ⟨(j, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n)).support =
      {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have aux_sym_8921 : aux_sym_377 p (1 : κ → ℝ) (Finsupp.single v (p ^ (n - 1))) = 1 := finsupp_eq_lem_4 hn 1 v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (aux_iff_lem_1923 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact aux_sym_8921.ge
  · refine (aux_sym_6919 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [aux_sym_8921]
    exact_mod_cast hk
  · rw [coeff_eq_of_mvpoly_lem_80]
    simp only [AlgHom.toLinearMap_apply, map_pow, aux_lem_23598]
    rfl

end AuxNs5262

open AuxNs5262 in
theorem sum_mem_of_mvpoly_prime_lem (p : ℕ) [Fact p.Prime] (n k k' G E : ℕ) (ι κ Φ Ψ : Type) [Fintype Φ] (w : ι → ℕ)
    (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ) (lam : Φ → ℕ) (μ : Φ → Ψ → MvPolynomial ι ℤ)
    (mu : Φ → Ψ → ℕ) (use : Φ → Finset Ψ) (τ : Ext ι Φ Ψ → ℝ) (t : ℝ) (P : AuxNs1114 p n ι) (hn : 0 < n)
    (hk : k + 3 ≤ k') (ht : 0 ≤ t) (h_step_36194 : ∀ l, τ (.inl l) = w l * t) (h_step_34731 : τ (.inr (.inl 1)) = t)
    (h_step_6416 : ∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤ ((G : ℝ) - E - lam f + mu f ψ) * t)
    (hP : P ∈ submoduleDef_45 p _ _ 1 k) (aux_sym_4200 : ∀ f, AuxNs562 p n k ρ w (Λ f) (μ f) (mu f) (use f) (E + lam f) P) :
    ∃ R : Φ → Ψ → AuxNs1114 p n ι,
      aux_sym_9980 p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ use f, aux_sym_9980 p n (X (.inr (.inr (.inr (f, ψ, false))))) *
          aux_sym_383 p n (R f ψ) ∈
        wittMvpolySubmoduleDef_24 p n k' (fun i => map (Int.castRingHom (AuxNs265 p)) (mvpolyFinsetSumDef_13 ρ Λ μ use i)) (fun _ => .inr (.inl 0))
          (fun _ => 1) τ (fun _ => (G + 1) * t) 1 ∧
      (∀ f, aux_sym_9980 p n (Λ f) * P - ∑ ψ ∈ use f, aux_sym_9980 p n (μ f ψ) * R f ψ ∈ submoduleDef_112 p n k ρ) ∧
      ∀ f, ∀ ψ ∈ use f, R f ψ ∈ submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 k := by
  classical
  have hR : ∀ f, ∃ R : Ψ → AuxNs1114 p n ι, (∀ ψ ∈ use f, R ψ ∈ submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 k ⊓
      submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) (fun l => (w l : ℝ)) (((E + lam f : ℕ) : ℝ) - mu f ψ)) ∧
      aux_sym_9980 p n (Λ f) * P - ∑ ψ ∈ use f, aux_sym_9980 p n (μ f ψ) * R ψ ∈ submoduleDef_112 p n k ρ := by
    intro f
    have h := aux_sym_4200 f
    unfold AuxNs562 at h
    obtain ⟨x, hx, z, hz, hxz⟩ := Submodule.mem_sup.1 h
    obtain ⟨R, h_step_51115, rfl⟩ := aux_lem_233 (use f) _ _ x hx
    exact ⟨R, h_step_51115, by rw [← hxz, add_sub_cancel_left]; exact hz⟩
  choose R h_step_51115 h_step_49300 using hR
  refine ⟨R, ?_, h_step_49300, fun f ψ hψ => (Submodule.mem_inf.1 (h_step_51115 f ψ hψ)).1⟩
  have aux_sym_6640 : (k : ℝ) + 3 ≤ k' := by exact_mod_cast hk
  have hb1 : ∀ a : Ext ι Φ Ψ, aux_sym_9980 p n (X a) ∈ submoduleDef_45 p (fun _ : Ext ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) 1 1 :=
    fun a => by rw [aux_sym_9980, map_X]; exact aux_mem_lem_2213 hn 1 a
  have h_step_30054 : ∀ a : Ext ι Φ Ψ, aux_sym_9980 p n (X a) ∈ submoduleDef_45 p (fun _ : Ext ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) τ (τ a) :=
    fun a => by rw [aux_sym_9980, map_X]; exact aux_mem_lem_2213 hn τ a
  have h_step_5390 := (aux_lem_9055 p (aux_sym_1256.aux_sym_7932 p) ι (Ext ι Φ Ψ) n Sum.inl 1 1 1 k zero_le_one (fun l => by simp)).1
  have h_step_45979 : ∀ x ∈ submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 k,
      aux_sym_383 p n (Φ := Φ) (Ψ := Ψ) x ∈ submoduleDef_45 p (fun _ : Ext ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) 1 k := fun x hx => by
    have := h_step_5390 (Submodule.mem_map_of_mem hx)
    rw [one_mul] at this
    rw [aux_eq_lem_243]
    exact this
  have h_step_52766 : ∀ f, ∀ ψ ∈ use f, aux_sym_383 p n (Φ := Φ) (Ψ := Ψ) (R f ψ) ∈
      submoduleDef_45 p (fun _ : Ext ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) 1 k :=
    fun f ψ hψ => h_step_45979 _ (Submodule.mem_inf.1 (h_step_51115 f ψ hψ)).1
  have h_step_13890 := h_step_45979 P hP
  have h_step_10506 : ∀ f, ∀ ψ ∈ use f, aux_sym_383 p n (Φ := Φ) (Ψ := Ψ) (R f ψ) ∈
      submoduleDef_45 p (fun _ : Ext ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) τ (t * (((E + lam f : ℕ) : ℝ) - mu f ψ)) := fun f ψ hψ => by
    have := (aux_lem_9055 p (aux_sym_1256.aux_sym_7932 p) ι (Ext ι Φ Ψ) n Sum.inl (fun l => (w l : ℝ)) τ t _ ht
      (fun l => by rw [h_step_36194, mul_comm])).1 (Submodule.mem_map_of_mem (Submodule.mem_inf.1 (h_step_51115 f ψ hψ)).2)
    rw [aux_eq_lem_243]
    exact this
  have hS : ∑ f, ∑ ψ ∈ use f, aux_sym_9980 p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))) : Ext ι Φ Ψ)) *
      aux_sym_383 p n (R f ψ) ∈ submoduleDef_45 p (fun _ : Ext ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) 1 (1 + k) :=
    sum_mem fun f _ => sum_mem fun ψ hψ => aux_sym_3570 (hb1 _) (h_step_52766 f ψ hψ)
  have aux_sym_1266 : _ ∈ submoduleDef_45 p (fun _ : Ext ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) 1 (k' : ℝ) := aux_sym_6652 (by linarith) (aux_sym_3570 (hb1 (Sum.inr (Sum.inl 1))) hS)
  have h_step_46322 : ∑ f, ∑ ψ ∈ use f, aux_sym_9980 p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))) : Ext ι Φ Ψ)) *
      aux_sym_383 p n (R f ψ) ∈ submoduleDef_45 p (fun _ : Ext ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) τ (G * t) :=
    sum_mem fun f _ => sum_mem fun ψ hψ => aux_sym_6652 (le_of_eq (by push_cast; ring))
      (aux_sym_3570 (aux_sym_6652 (h_step_6416 f ψ) (h_step_30054 _)) (h_step_10506 f ψ hψ))
  have h_step_4673 := h_step_30054 (Sum.inr (Sum.inl 1))
  rw [h_step_34731] at h_step_4673
  have h_step_10546 : _ ∈ submoduleDef_45 p (fun _ : Ext ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) τ (((G : ℝ) + 1) * t) :=
    aux_sym_6652 (le_of_eq (by ring)) (aux_sym_3570 h_step_4673 h_step_46322)
  have h_step_30039 : wittMvpolySubmoduleDef_24 p n k' (fun i => map (Int.castRingHom (AuxNs265 p)) (mvpolyFinsetSumDef_13 ρ Λ μ use i))
      (fun _ => (Sum.inr (Sum.inl 0) : Ext ι Φ Ψ)) (fun _ => 1) τ (fun _ => ((G : ℝ) + 1) * t) 1 =
      null (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k' (fun i => symbol p n (mvpolyFinsetSumDef_13 ρ Λ μ use i)) τ
        (fun _ => ((G : ℝ) + 1) * t) (fun _ _ => aux_sym_9980 p n (X (Sum.inr (Sum.inl 0)))) (0 + 1) := by
    simp only [wittMvpolySubmoduleDef_24, witt_eval_eq_of_mvpoly_lem_5, aux_sym_9980, map_X, pow_one]
  rw [h_step_30039, null]
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨aux_sym_1266, h_step_10546⟩,
    (Submodule.mem_iInf _).2 fun _ => SetLike.le_def.1 (mul_le_mul' le_sup_left le_rfl) ?_⟩)
  have h_step_2030 := aux_lem_3324 use (aux_sym_9980 p n (X (Sum.inr (Sum.inl 0)))) (aux_sym_9980 p n (X (Sum.inr (Sum.inl 1))))
    (aux_sym_9980 p n (X (Sum.inr (Sum.inl 2)))) (aux_sym_9980 p n (X (Sum.inr (Sum.inl 3))))
    (aux_sym_383 p n (Φ := Φ) (Ψ := Ψ) P) (aux_sym_9980 p n (mvpolyFinsetSumDef_13 ρ Λ μ use (Sum.inr (Sum.inl ()))))
    (fun f => aux_sym_9980 p n (X (Sum.inr (Sum.inr (Sum.inl (f, false))))))
    (fun f => aux_sym_9980 p n (X (Sum.inr (Sum.inr (Sum.inl (f, true))))))
    (fun f => aux_sym_9980 p n (rename Sum.inl (Λ f)))
    (fun f => aux_sym_383 p n (Φ := Φ) (Ψ := Ψ) (aux_sym_9980 p n (Λ f) * P - ∑ ψ ∈ use f, aux_sym_9980 p n (μ f ψ) * R f ψ))
    (fun f => ∑ ψ ∈ use f, aux_sym_9980 p n (rename Sum.inl (μ f ψ)) * aux_sym_383 p n (Φ := Φ) (Ψ := Ψ) (R f ψ))
    (fun f ψ => aux_sym_9980 p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))))))
    (fun f ψ => aux_sym_9980 p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, true))))))
    (fun f ψ => aux_sym_9980 p n (rename Sum.inl (μ f ψ)))
    (fun f ψ => aux_sym_383 p n (Φ := Φ) (Ψ := Ψ) (R f ψ))
    (fun f ψ => aux_sym_9980 p n (mvpolyFinsetSumDef_13 ρ Λ μ use (Sum.inr (Sum.inr (f, ψ, false)))))
    (fun f ψ => aux_sym_9980 p n (mvpolyFinsetSumDef_13 ρ Λ μ use (Sum.inr (Sum.inr (f, ψ, true)))))
    (by simp [mvpolyFinsetSumDef_13, aux_sym_9980]) (fun f ψ hψ => by simp [mvpolyFinsetSumDef_13, hψ, aux_sym_9980])
    (fun f ψ hψ => by simp [mvpolyFinsetSumDef_13, hψ, aux_sym_9980]) (fun _ => rfl)
    (fun f => by simp only [map_sub, map_mul, map_sum, eq_of_mvpoly_lem_7])
  beta_reduce at h_step_2030
  rw [h_step_2030]
  have hrel : ∀ j, aux_sym_9980 p n (mvpolyFinsetSumDef_13 ρ Λ μ use j) ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k' (fun i => symbol p n (mvpolyFinsetSumDef_13 ρ Λ μ use i)) :=
    fun j => mem_of_mvpoly_lem_87 hn k' (by omega) _ j
  have hN : ∀ {x y : AuxNs1114 p n (Ext ι Φ Ψ)}, x ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k' (fun i => symbol p n (mvpolyFinsetSumDef_13 ρ Λ μ use i)) →
      y ∈ submoduleDef_45 p (fun _ : Ext ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) 1 (k' : ℝ) →
      x * y ∈ (Submodule.span (aux_sym_1256.aux_sym_7932 p) {aux_sym_9980 p n (X (Sum.inr (Sum.inl 0) : Ext ι Φ Ψ))} ⊔
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k' (fun i => symbol p n (mvpolyFinsetSumDef_13 ρ Λ μ use i))) *
          submoduleDef_45 p (fun _ : Ext ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) 1 (k' : ℝ) :=
    fun hx hy => Submodule.mul_mem_mul (Submodule.mem_sup_right hx) hy
  have hW : aux_sym_9980 p n (X (Sum.inr (Sum.inl 3))) * aux_sym_383 p n (Φ := Φ) (Ψ := Ψ) P +
      ∑ f, ∑ ψ ∈ use f, aux_sym_9980 p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, true))))) * aux_sym_383 p n (R f ψ) -
      aux_sym_9980 p n (X (Sum.inr (Sum.inl 2))) * aux_sym_9980 p n (X (Sum.inr (Sum.inl 1))) *
        ∑ f, ∑ ψ ∈ use f, aux_sym_9980 p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))))) * aux_sym_383 p n (R f ψ) ∈
      submoduleDef_45 p (fun _ : Ext ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) 1 (k' : ℝ) :=
    sub_mem (add_mem (aux_sym_6652 (by linarith) (aux_sym_3570 (hb1 _) h_step_13890))
      (sum_mem fun f _ => sum_mem fun ψ hψ => aux_sym_6652 (by linarith) (aux_sym_3570 (hb1 _) (h_step_52766 f ψ hψ))))
      (aux_sym_6652 (by linarith) (aux_sym_3570 (aux_sym_3570 (hb1 _) (hb1 _)) hS))
  have h_step_16724 : ∀ i, (fun i => symbol p n (mvpolyFinsetSumDef_13 ρ Λ μ use i)) (Sum.inl i) =
      WittVector.map (algHomDef_104 (aux_sym_1256.aux_sym_7932 p) n (Sum.inl : ι → Ext ι Φ Ψ)).toRingHom (symbol p n (ρ i)) := fun i => by
    show symbol p n (rename Sum.inl (ρ i)) = _
    rw [witt_eval_eq_of_mvpoly_lem_5, witt_eval_eq_of_mvpoly_lem_5, map_rename, aux_lem_10393]
  have h_step_26491 := aux_lem_24976 aux_lem_9055 aux_lem_28312 p (aux_sym_1256.aux_sym_7932 p) ι (Ext ι Φ Ψ) κ _ n k k' Sum.inl Sum.inl
    (fun i => symbol p n (ρ i)) (fun i => symbol p n (mvpolyFinsetSumDef_13 ρ Λ μ use i)) (by omega) h_step_16724
  have aux_sym_4595 : ∀ f, aux_sym_383 p n (Φ := Φ) (Ψ := Ψ) (aux_sym_9980 p n (Λ f) * P - ∑ ψ ∈ use f, aux_sym_9980 p n (μ f ψ) * R f ψ) ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k' (fun i => symbol p n (mvpolyFinsetSumDef_13 ρ Λ μ use i)) *
        submoduleDef_45 p (fun _ : Ext ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) 1 ((1 : ℝ) * k) := fun f => by
    rw [aux_eq_lem_243]
    have := Submodule.mem_map_of_mem (f := (algHomDef_104 (aux_sym_1256.aux_sym_7932 p) n (Sum.inl : ι → Ext ι Φ Ψ)).toLinearMap) (h_step_49300 f)
    rw [submoduleDef_112, Submodule.map_mul] at this
    exact SetLike.le_def.1 (mul_le_mul' h_step_26491 h_step_5390) this
  have h_step_37672 : submoduleDef_45 p (fun _ : Ext ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) 1 ((1 : ℝ) * k) *
      submoduleDef_45 p (fun _ : Ext ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) 1 2 ≤ submoduleDef_45 p (fun _ : Ext ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) 1 (k' : ℝ) :=
    Submodule.mul_le.2 fun a ha b hb => aux_sym_6652 (by linarith) (aux_sym_3570 ha hb)
  refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) hW) ?_
  refine add_mem (add_mem (add_mem (hN (hrel _) (aux_sym_6652 (by linarith) h_step_13890)) ?_) ?_) (sum_mem fun f _ => ?_)
  · exact sum_mem fun f _ => sum_mem fun ψ hψ => hN (hrel _) (aux_sym_6652 (by linarith) (h_step_52766 f ψ hψ))
  · exact sum_mem fun f _ => sum_mem fun ψ hψ => hN (hrel _) (aux_sym_6652 (by linarith) (aux_sym_3570 (hb1 _) (h_step_52766 f ψ hψ)))
  · rw [show ∀ a b : AuxNs1114 p n (Ext ι Φ Ψ), a * b = b * a from fun a b => mul_comm a b]
    have h2 : aux_sym_9980 p n (X (Sum.inr (Sum.inr (Sum.inl (f, true))))) - aux_sym_9980 p n (X (Sum.inr (Sum.inl 1))) *
        aux_sym_9980 p n (X (Sum.inr (Sum.inr (Sum.inl (f, false))))) ∈
        submoduleDef_45 p (fun _ : Ext ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) 1 2 :=
      sub_mem (aux_sym_6652 (by norm_num) (hb1 _)) (aux_sym_6652 (by norm_num) (aux_sym_3570 (hb1 _) (hb1 _)))
    have h3 := Submodule.mul_mem_mul (aux_sym_4595 f) h2
    rw [mul_assoc] at h3
    exact SetLike.le_def.1 (mul_le_mul' le_sup_right le_rfl) (SetLike.le_def.1 (mul_le_mul' le_rfl h_step_37672) h3)

theorem aux_lem_20201 : AuxNs5262 := by
  intro p _ n k k' G E ι κ Φ Ψ _ w ρ Λ lam μ mu use τ t P hn hk ht h_step_36194 h_step_34731 h_step_6416 hP aux_sym_4200
  obtain ⟨R, h₁, h₂, -⟩ := sum_mem_of_mvpoly_prime_lem p n k k' G E ι κ Φ Ψ w ρ Λ lam μ mu use τ t P hn hk ht h_step_36194 h_step_34731 h_step_6416 hP aux_sym_4200
  exact ⟨R, h₁, h₂⟩

end aux_sym_5167.Flat
