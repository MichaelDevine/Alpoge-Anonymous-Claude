import Proofs.NumberField.NumberFieldPlaceMvpoly91
import Proofs.WittVector.WittMvpolySubmoduleMem12
import Proofs.MvPolynomial.MvpolyFinsuppEq
import Proofs.WittVector.WittMvpolyPrimeEq4
import Proofs.MvPolynomial.Mvpoly13

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42

namespace AuxNs5802

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem aux_lem_24535 {ι ι' : Type} (f : ι → ι') :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (fun l => aux_sym_3790 p (fun _ : ι' => n) (aux_sym_1256.aux_sym_7932 p) (f l)) =
      algHomDef_104 (aux_sym_1256.aux_sym_7932 p) n f := by
  refine AlgHom.ext fun G => ?_
  rw [← aux_lem_28312 p (aux_sym_1256.aux_sym_7932 p) _ ι ι' n f (aux_sym_3790 p (fun _ : ι' => n) (aux_sym_1256.aux_sym_7932 p)) G, aux_eq_lem_5603]

theorem of_mvpoly_lem_236 {ι ι' : Type} (f : ι → ι') (h : MvPolynomial ι (aux_sym_1256.aux_sym_7932 p)) :
    algHomDef_104 (aux_sym_1256.aux_sym_7932 p) n f (aux_sym_2528 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) h) =
      aux_sym_2528 p (fun _ : ι' => n) (aux_sym_1256.aux_sym_7932 p) (rename f h) := by
  have e : (algHomDef_104 (aux_sym_1256.aux_sym_7932 p) n f).comp (aux_sym_2528 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) =
      (aux_sym_2528 p (fun _ : ι' => n) (aux_sym_1256.aux_sym_7932 p)).comp (rename f) :=
    algHom_ext fun l => by
      simp only [AlgHom.comp_apply, rename_X]
      exact aux_lem_4861 p _ _ _ n f l
  exact DFunLike.congr_fun e h

theorem eq_of_mvpoly_lem_180 {ι ι' : Type} (f : ι → ι') (g : MvPolynomial ι ℤ) :
    algHomDef_104 (aux_sym_1256.aux_sym_7932 p) n f (aux_sym_9980 p n g) = aux_sym_9980 p n (rename f g) := by
  rw [aux_sym_9980, aux_sym_9980, of_mvpoly_lem_236, map_rename]

theorem aux_eq_lem_6642 {ι ι' ι'' : Type} (f : ι → ι') (g : ι' → ι'') (Q : AuxNs1114 p n ι) :
    algHomDef_104 (aux_sym_1256.aux_sym_7932 p) n g (algHomDef_104 (aux_sym_1256.aux_sym_7932 p) n f Q) = algHomDef_104 (aux_sym_1256.aux_sym_7932 p) n (g ∘ f) Q := by
  simp only [algHomDef_104]
  exact rename_rename _ _ Q

theorem eq_of_mvpoly_lem_202 {ι : Type} (a b : MvPolynomial ι ℤ) : aux_sym_9980 p n (a * b) = aux_sym_9980 p n a * aux_sym_9980 p n b := by
  simp only [aux_sym_9980, map_mul]

theorem eq_of_mvpoly_lem_169 {ι : Type} (a b : MvPolynomial ι ℤ) : aux_sym_9980 p n (a - b) = aux_sym_9980 p n a - aux_sym_9980 p n b := by
  simp only [aux_sym_9980, map_sub]

theorem sum_eq_of_mvpoly_finset_lem_2 {ι α : Type} (s : Finset α) (a : α → MvPolynomial ι ℤ) :
    aux_sym_9980 p n (∑ i ∈ s, a i) = ∑ i ∈ s, aux_sym_9980 p n (a i) := by
  simp only [aux_sym_9980, map_sum]

theorem aux_mem_lem_2416 {ι : Type} (ω : ι → ℝ) :
    (1 : AuxNs1114 p n ι) ∈ submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) ω 0 := by
  simpa using aux_mem_lem_1507 (p := p) (Submodule.zero_mem (submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) ω 0)) 0

theorem prod_mem_lem_31 {ι α : Type} (ω : ι → ℝ) (s : Finset α) (Q : α → AuxNs1114 p n ι) (γ : α → ℝ)
    (h : ∀ i ∈ s, Q i ∈ submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) ω (γ i)) :
    ∏ i ∈ s, Q i ∈ submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_mem_lem_2416 (p := p) (n := n) ω
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact aux_sym_3570 (h b (Finset.mem_insert_self b s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mem_of_mvpoly_sum_lem (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (γ : ℝ) (g : MvPolynomial ι (aux_sym_1256.aux_sym_7932 p))
    (h : ∀ a ∈ g.support, (a.sum fun l m => (m : ℝ) * ω l) ≤ γ) :
    aux_sym_2528 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) g ∈ submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) ω γ := by
  classical
  rw [g.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aux_sym_2528, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (AuxNs5262.aux_sym_6652 (h a ha) ?_)
  refine prod_mem_lem_31 ω a.support _ _ fun l _ => ?_
  have hX := AuxNs5262.aux_mem_lem_2213 (p := p) hn ω l
  rw [aux_sym_2528, aeval_X] at hX
  exact aux_mem_lem_1507 hX (a l)

theorem mem_of_submodule_lem_61 {ι : Type} (A : Submodule (aux_sym_1256.aux_sym_7932 p) (AuxNs1114 p n ι)) {a b c : ℝ} {x y : AuxNs1114 p n ι}
    (hx : x ∈ A * submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 a) (hy : y ∈ submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 b)
    (hab : a + b ≤ c) : x * y ∈ A * submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 c := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact Submodule.mul_le.2 (fun u hu v aux_sym_6589 => Submodule.mul_mem_mul hu
    (Submodule.mul_le.2 (fun u' hu' v' hv' => AuxNs5262.aux_sym_6652 hab (aux_sym_3570 hu' hv')) aux_sym_6589)) h

theorem aux_le_lem_3350 {ι κ : Type} {k k' : ℕ} (hk : k ≤ k') (r : aux_sym_3628 p κ (AuxNs1114 p n ι)) :
    aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k r ≤ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k' r :=
  Submodule.map_mono (inf_le_inf_left _ fun _ hQ => AuxNs5262.aux_sym_6652 (by exact_mod_cast hk) hQ)

theorem aux_lem_3324 {A Φ Ψ : Type} [CommRing A] [Fintype Φ] (use : Φ → Finset Ψ) (M β P : A) (B L D : Φ → A)
    (μ Y R r : Φ → Ψ → A) (hD : ∀ f, D f = L f * P - ∑ ψ ∈ use f, μ f ψ * R f ψ)
    (hr : ∀ f, ∀ ψ ∈ use f, r f ψ = β * Y f ψ - B f * μ f ψ) :
    M * (∑ f, B f * L f) * P = M * ∑ f, B f * D f - ∑ f, ∑ ψ ∈ use f, r f ψ * (M * R f ψ) +
      β * (M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ) := by
  have hf : ∀ f, M * (B f * L f) * P = M * (B f * D f) - ∑ ψ ∈ use f, r f ψ * (M * R f ψ) +
      β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ) := by
    intro f
    have hs : ∑ ψ ∈ use f, r f ψ * (M * R f ψ) =
        β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ) - M * (B f * ∑ ψ ∈ use f, μ f ψ * R f ψ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ψ hψ => by rw [hr f ψ hψ]; ring
    rw [hs, hD]
    ring
  calc M * (∑ f, B f * L f) * P = ∑ f, M * (B f * L f) * P := by rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ f, (M * (B f * D f) - ∑ ψ ∈ use f, r f ψ * (M * R f ψ) + β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ)) :=
      Finset.sum_congr rfl fun f _ => hf f
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

end AuxNs5802

open AuxNs5802 in
theorem aux_lem_21770 : auxDef_3376 := by
  intro h_step_55487 F _ _ ι κ Φ Ψ _ p _ n k k' G W j c x u e τ γ t h hn hk ht hu0 he0 h_step_29846 h_step_36194 h_step_34731 h_step_6416 h_step_10938 hh
  classical
  have aux_sym_6640 : 1 ≤ k' := by omega
  have h0 := h_step_55487 p n k ι (auxDef_3233 ι Φ Ψ) κ _ (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl) c.ρ
    (mvpolyFinsetDef_4 c.ρ c.Λ c.μ c.use x j) (x 0) (fun _ => Sum.inl (Sum.inl (x 0))) (fun _ => 1) τ γ
    (fun i => by simp only [Function.comp_apply, mvpolyFinsetDef_4, mvpolyFinsetSumDef_13, rename_rename]) rfl rfl
  have h1 := h_step_55487 p n k' (Ext ι Φ Ψ) (auxDef_3233 ι Φ Ψ) (κ ⊕ Unit ⊕ Φ × Ψ × Bool) _ Sum.inl Sum.inl
    (mvpolyFinsetSumDef_13 c.ρ c.Λ c.μ c.use) (mvpolyFinsetDef_4 c.ρ c.Λ c.μ c.use x j) (Sum.inr (Sum.inl 0)) u e τ γ
    (fun i => rfl) hu0 he0
  dsimp only at h0 h1
  rw [aux_lem_24535 (Sum.inl ∘ Sum.inl)] at h0
  rw [aux_lem_24535 Sum.inl] at h1
  obtain ⟨h_step_28110, -, h_step_47511, -⟩ := h0
  obtain ⟨-, -, -, h_step_28146⟩ := h1
  rw [h_step_29846] at h_step_28146
  have hb1 : ∀ a : auxDef_3233 ι Φ Ψ, aux_sym_9980 p n (X a) ∈ submoduleDef_45 p (fun _ : auxDef_3233 ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) 1 1 :=
    fun a => by rw [aux_sym_9980, map_X]; exact AuxNs5262.aux_mem_lem_2213 hn 1 a
  have h_step_30054 : ∀ a : auxDef_3233 ι Φ Ψ, aux_sym_9980 p n (X a) ∈ submoduleDef_45 p (fun _ : auxDef_3233 ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) τ (τ a) :=
    fun a => by rw [aux_sym_9980, map_X]; exact AuxNs5262.aux_mem_lem_2213 hn τ a
  have hΛ : ∀ f, aux_sym_9980 p n (c.Λ f) ∈ submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 k ⊓
      submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) (fun l => (c.w l : ℝ)) (c.lam f) := by
    intro f
    obtain ⟨⟨aux_sym_8921, -, hw, -⟩, -, -⟩ := c.lead f
    refine Submodule.mem_inf.2 ⟨mem_of_mvpoly_sum_lem hn _ _ _ fun a ha => ?_, mem_of_mvpoly_sum_lem hn _ _ _ fun a ha => ?_⟩
    · have ha' := support_map_subset _ _ ha
      have e : (a.sum fun l m => (m : ℝ) * (1 : ι → ℝ) l) = ((a.sum fun _ m => m : ℕ) : ℝ) := by
        simp [Finsupp.sum]
      rw [e]
      exact_mod_cast (le_totalDegree ha').trans aux_sym_8921
    · have ha' := support_map_subset _ _ ha
      have hwa := hw (mem_support_iff.1 ha')
      have e : (a.sum fun l m => (m : ℝ) * (c.w l : ℝ)) = ((Finsupp.weight c.w a : ℕ) : ℝ) := by
        simp [Finsupp.weight_apply, Finsupp.sum]
      rw [e, hwa]
  have aux_sym_9303 : ∀ f, aux_sym_9980 p n (rename (Sum.inl ∘ Sum.inl : ι → auxDef_3233 ι Φ Ψ) (c.Λ f)) ∈
      submoduleDef_45 p (fun _ : auxDef_3233 ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) 1 k := fun f => by
    rw [← eq_of_mvpoly_lem_180]
    exact h_step_47511 _ _ (Submodule.mem_inf.1 (hΛ f)).1
  have h_step_10156 : ∀ f, aux_sym_9980 p n (rename (Sum.inl ∘ Sum.inl : ι → auxDef_3233 ι Φ Ψ) (c.Λ f)) ∈
      submoduleDef_45 p (fun _ : auxDef_3233 ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) τ (t * c.lam f) := fun f => by
    rw [← eq_of_mvpoly_lem_180]
    exact (aux_lem_9055 p (aux_sym_1256.aux_sym_7932 p) ι (auxDef_3233 ι Φ Ψ) n (Sum.inl ∘ Sum.inl) (fun l => (c.w l : ℝ)) τ t (c.lam f) ht
      (fun l => by rw [Function.comp_apply, h_step_36194, mul_comm])).1
      (Submodule.mem_map_of_mem (Submodule.mem_inf.1 (hΛ f)).2)
  have h_step_54887 : aux_sym_9980 p n (omega (Ψ := Ψ) c.Λ) = aux_sym_9980 p n (X (.inl (.inr (.inl 1)))) *
      ∑ f, aux_sym_9980 p n (X (.inr (.inr f))) * aux_sym_9980 p n (rename (Sum.inl ∘ Sum.inl : ι → auxDef_3233 ι Φ Ψ) (c.Λ f)) := by
    rw [omega, eq_of_mvpoly_lem_202, sum_eq_of_mvpoly_finset_lem_2]
    simp only [eq_of_mvpoly_lem_202]
  have h_step_12600 : aux_sym_9980 p n (omega (Ψ := Ψ) c.Λ) ∈ submoduleDef_45 p (fun _ : auxDef_3233 ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) 1 (2 * k + 2 : ℕ) := by
    rw [h_step_54887]
    refine AuxNs5262.aux_sym_6652 ?_ (aux_sym_3570 (hb1 _) (Submodule.sum_mem _ fun f _ => aux_sym_3570 (hb1 _) (aux_sym_9303 f)))
    push_cast
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have h_step_16079 : aux_sym_9980 p n (omega (Ψ := Ψ) c.Λ) ∈ submoduleDef_45 p (fun _ : auxDef_3233 ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) τ ((W + 1) * t) := by
    rw [h_step_54887]
    have h_step_12338 : ∀ f, aux_sym_9980 p n (X (.inr (.inr f))) * aux_sym_9980 p n (rename (Sum.inl ∘ Sum.inl : ι → auxDef_3233 ι Φ Ψ) (c.Λ f)) ∈
        submoduleDef_45 p (fun _ : auxDef_3233 ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) τ (W * t) := fun f =>
      AuxNs5262.aux_sym_6652 (le_of_eq (by ring)) (aux_sym_3570 (AuxNs5262.aux_sym_6652 (h_step_10938 f) (h_step_30054 _)) (h_step_10156 f))
    refine AuxNs5262.aux_sym_6652 (le_of_eq ?_) (aux_sym_3570 (h_step_30054 _) (Submodule.sum_mem _ fun f _ => h_step_12338 f))
    rw [h_step_34731]
    ring
  refine ⟨Submodule.mem_inf.2 ⟨h_step_12600, h_step_16079⟩, ?_⟩
  set T := aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k' (fun i => symbol p n (mvpolyFinsetDef_4 c.ρ c.Λ c.μ c.use x j i)) ⊔
    wittMvpolySubmoduleDef_24 p n k' (fun i => map (Int.castRingHom (AuxNs265 p)) (mvpolyFinsetDef_4 c.ρ c.Λ c.μ c.use x j i)) u e τ γ 1
  have h_step_2030 : ∀ P, c.auxDef_11207 p P → aux_sym_9980 p n (omega (Ψ := Ψ) c.Λ) * algHomDef_104 (aux_sym_1256.aux_sym_7932 p) n
      (Sum.inl ∘ Sum.inl : ι → auxDef_3233 ι Φ Ψ) P ∈ T * submoduleDef_45 p (fun _ : auxDef_3233 ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) 1 ((k : ℝ) + 2) := by
    intro P hP
    obtain ⟨R, hN, h_step_49300, h_step_51560⟩ := sum_mem_of_mvpoly_prime_lem p n k k' G c.E ι κ Φ Ψ c.w c.ρ c.Λ c.lam c.μ c.mu c.use
      (τ ∘ Sum.inl) t P hn hk ht (fun l => h_step_36194 l) h_step_34731 (fun f ψ => h_step_6416 f ψ) hP.1 hP.2
    have hN1 := h_step_28146 _ hN
    have h_step_9066 : algHomDef_104 (aux_sym_1256.aux_sym_7932 p) n (Sum.inl : Ext ι Φ Ψ → auxDef_3233 ι Φ Ψ)
        (aux_sym_9980 p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ c.use f, aux_sym_9980 p n (X (.inr (.inr (.inr (f, ψ, false))))) *
          aux_sym_383 p n (R f ψ)) =
        aux_sym_9980 p n (X (.inl (.inr (.inl 1)))) * ∑ f, ∑ ψ ∈ c.use f,
          aux_sym_9980 p n (X (.inl (.inr (.inr (.inr (f, ψ, false)))))) *
            algHomDef_104 (aux_sym_1256.aux_sym_7932 p) n (Sum.inl ∘ Sum.inl : ι → auxDef_3233 ι Φ Ψ) (R f ψ) := by
      simp only [map_mul, map_sum, eq_of_mvpoly_lem_180, rename_X, AuxNs5262.aux_eq_lem_243, aux_eq_lem_6642]
    have hD : ∀ f, algHomDef_104 (aux_sym_1256.aux_sym_7932 p) n (Sum.inl ∘ Sum.inl : ι → auxDef_3233 ι Φ Ψ)
        (aux_sym_9980 p n (c.Λ f) * P - ∑ ψ ∈ c.use f, aux_sym_9980 p n (c.μ f ψ) * R f ψ) =
        aux_sym_9980 p n (rename (Sum.inl ∘ Sum.inl : ι → auxDef_3233 ι Φ Ψ) (c.Λ f)) *
          algHomDef_104 (aux_sym_1256.aux_sym_7932 p) n (Sum.inl ∘ Sum.inl : ι → auxDef_3233 ι Φ Ψ) P -
        ∑ ψ ∈ c.use f, aux_sym_9980 p n (rename (Sum.inl ∘ Sum.inl : ι → auxDef_3233 ι Φ Ψ) (c.μ f ψ)) *
          algHomDef_104 (aux_sym_1256.aux_sym_7932 p) n (Sum.inl ∘ Sum.inl : ι → auxDef_3233 ι Φ Ψ) (R f ψ) := by
      intro f
      simp only [map_sub, map_mul, map_sum, eq_of_mvpoly_lem_180]
    have hr : ∀ f, ∀ ψ ∈ c.use f, aux_sym_9980 p n (mvpolyFinsetDef_4 c.ρ c.Λ c.μ c.use x j (.inr (.inr (f, ψ)))) =
        aux_sym_9980 p n (X (.inr (.inl 4))) * aux_sym_9980 p n (X (.inl (.inr (.inr (.inr (f, ψ, false)))))) -
          aux_sym_9980 p n (X (.inr (.inr f))) * aux_sym_9980 p n (rename (Sum.inl ∘ Sum.inl : ι → auxDef_3233 ι Φ Ψ) (c.μ f ψ)) := by
      intro f ψ hψ
      simp only [mvpolyFinsetDef_4, if_pos hψ, eq_of_mvpoly_lem_169, eq_of_mvpoly_lem_202]
    rw [h_step_54887, aux_lem_3324 (c.use) _ _ _ _ _ _ _ _ _ (fun f ψ => aux_sym_9980 p n (mvpolyFinsetDef_4 c.ρ c.Λ c.μ c.use x j (.inr (.inr (f, ψ)))))
      hD hr, ← h_step_9066]
    have h_step_20611 : aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (fun i => symbol p n (mvpolyFinsetDef_4 c.ρ c.Λ c.μ c.use x j i)) ≤ T :=
      (aux_le_lem_3350 (by omega) _).trans le_sup_left
    refine add_mem (sub_mem ?_ ?_) ?_
    · rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun f _ => ?_
      have hx := h_step_28110 _ (h_step_49300 f)
      have hx' : _ ∈ T * submoduleDef_45 p (fun _ : auxDef_3233 ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) 1 k :=
        Submodule.mul_le.2 (fun a ha b hb => Submodule.mul_mem_mul (h_step_20611 ha) hb) hx
      rw [show ∀ a b d : AuxNs1114 p n (auxDef_3233 ι Φ Ψ), a * (b * d) = d * (a * b) from fun a b d => by ring]
      exact mem_of_submodule_lem_61 T hx' (aux_sym_3570 (hb1 _) (hb1 _)) (by norm_num)
    · refine Submodule.sum_mem _ fun f _ => Submodule.sum_mem _ fun ψ hψ => ?_
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (AuxNs5262.mem_of_mvpoly_lem_87 hn k' aux_sym_6640 _ _)) ?_
      exact AuxNs5262.aux_sym_6652 (by linarith) (aux_sym_3570 (hb1 _) (h_step_47511 _ _ (h_step_51560 f ψ hψ)))
    · rw [mul_comm (aux_sym_9980 p n (X (Sum.inr (Sum.inl 4)) : MvPolynomial (auxDef_3233 ι Φ Ψ) ℤ))]
      exact Submodule.mul_mem_mul (Submodule.mem_sup_right hN1) (AuxNs5262.aux_sym_6652 (by
        have : (0 : ℝ) ≤ k := k.cast_nonneg
        linarith) (hb1 _))
  have h_step_36098 : aux_sym_2528 p (fun _ : auxDef_3233 ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) (rename ![.inl (.inl (x 0)), .inl (.inl (x 1))] h) =
      algHomDef_104 (aux_sym_1256.aux_sym_7932 p) n (Sum.inl ∘ Sum.inl : ι → auxDef_3233 ι Φ Ψ) (aux_sym_2528 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) (rename x h)) := by
    have hx : (![.inl (.inl (x 0)), .inl (.inl (x 1))] : Fin 2 → auxDef_3233 ι Φ Ψ) = (Sum.inl ∘ Sum.inl) ∘ x := by
      funext i
      fin_cases i <;> rfl
    rw [of_mvpoly_lem_236, rename_rename, hx]
  rw [h_step_36098]
  suffices hS : ∀ y ∈ Submodule.span (aux_sym_1256.aux_sym_7932 p) {P | c.auxDef_11207 p P} * submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 k,
      aux_sym_9980 p n (omega (Ψ := Ψ) c.Λ) * algHomDef_104 (aux_sym_1256.aux_sym_7932 p) n (Sum.inl ∘ Sum.inl : ι → auxDef_3233 ι Φ Ψ) y ∈
        T * submoduleDef_45 p (fun _ : auxDef_3233 ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) 1 (2 * k + 2 : ℕ) from hS _ hh
  intro y hy
  refine Submodule.mul_induction_on hy (fun m hm q hq => ?_) (fun a b ha hb => by rw [map_add, mul_add]; exact add_mem ha hb)
  refine Submodule.span_induction (p := fun m _ => aux_sym_9980 p n (omega (Ψ := Ψ) c.Λ) *
      algHomDef_104 (aux_sym_1256.aux_sym_7932 p) n (Sum.inl ∘ Sum.inl : ι → auxDef_3233 ι Φ Ψ) (m * q) ∈
        T * submoduleDef_45 p (fun _ : auxDef_3233 ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) 1 (2 * k + 2 : ℕ))
    (fun P hP => ?_) (by simp) (fun a b _ _ ha hb => by rw [add_mul, map_add, mul_add]; exact add_mem ha hb)
    (fun r a _ ha => by rw [smul_mul_assoc, map_smul, mul_smul_comm]; exact Submodule.smul_mem _ r ha) hm
  rw [map_mul, ← mul_assoc]
  exact mem_of_submodule_lem_61 T (h_step_2030 P hP) (h_step_47511 _ _ hq) (by push_cast; linarith)

end aux_sym_5167.Flat
