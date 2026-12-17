module
public import Proofs.WittVector.WittNumberFieldPlace6

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_286
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 NumberField Module aux_sym_4157 Height

theorem aux_sym_3449 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}
    {x y : ℝ} {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω x) (h : x ≤ y) : Q ∈ submoduleDef_45 p dep K ω y :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem place_log_of_number_field_lem {F φ : Type} [Field F] [NumberField F] [Finite φ] (x : φ → F)
    (hx : ∀ f, x f ≠ 0) (b : FinitePlace F → φ) :
    (Function.support fun w : FinitePlace F => Real.log (w (x (b w)))).Finite := by
  refine (Set.finite_iUnion (f := fun f => Function.mulSupport fun w : FinitePlace F => w (x f))
    fun f => FinitePlace.hasFiniteMulSupport (hx f)).subset fun w hw => Set.mem_iUnion.2 ⟨b w, ?_⟩
  rw [Function.mem_support] at hw
  rw [Function.mem_mulSupport]
  intro h1
  exact hw (by rw [h1, Real.log_one])

theorem eq_of_number_field_place_lem_15 {F φ : Type} [Field F] [NumberField F] [Finite φ] (x y : φ → F) (hx : ∀ f, x f ≠ 0)
    (hy : ∀ f, y f ≠ 0) (m k : ℕ) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    numberFieldPlaceLogDef_2 (fun f => x f ^ m * y f ^ k) a b = m * numberFieldPlaceLogDef_2 x a b + k * numberFieldPlaceLogDef_2 y a b := by
  have key : ∀ r t : ℝ, r ≠ 0 → t ≠ 0 → Real.log (r ^ m * t ^ k) = m * Real.log r + k * Real.log t :=
    fun r t hr aux_sym_9449 => by rw [Real.log_mul (pow_ne_zero _ hr) (pow_ne_zero _ aux_sym_9449), Real.log_pow, Real.log_pow]
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v) ^ m * y (a v) ^ k)) =
      m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v))) +
        k * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (y (a v))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, map_pow, map_pow, key _ _ (InfinitePlace.pos_iff.2 (hx _)).ne' (InfinitePlace.pos_iff.2 (hy _)).ne']
    ring
  have hs : ∀ (z : φ → F) (c : ℝ), (∀ f, z f ≠ 0) →
      (Function.support fun w : FinitePlace F => c * Real.log (w (z (b w)))).Finite := fun z c hz =>
    (place_log_of_number_field_lem z hz b).subset fun w hw => by
      rw [Function.mem_support] at hw ⊢
      exact right_ne_zero_of_mul hw
  have e2 : ∑ᶠ w : FinitePlace F, Real.log (w (x (b w) ^ m * y (b w) ^ k)) =
      m * ∑ᶠ w : FinitePlace F, Real.log (w (x (b w))) + k * ∑ᶠ w : FinitePlace F, Real.log (w (y (b w))) := by
    rw [mul_finsum, mul_finsum, ← finsum_add_distrib (hs x m hx) (hs y k hy)]
    refine finsum_congr fun w => ?_
    rw [map_mul, map_pow, map_pow, key _ _ (FinitePlace.pos_iff.2 (hx _)).ne' (FinitePlace.pos_iff.2 (hy _)).ne']
  simp only [numberFieldPlaceLogDef_2]
  rw [e1, e2]
  ring

theorem place_log_le_of_number_field_lem_6 (sizes : numberFieldPlaceSumDef) {F Φ : Type} [Field F] [NumberField F] [Fintype Φ]
    (v : Φ → F) (aux_sym_6589 : ∀ g, v g ≠ 0) (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w))) + ∑ᶠ w : FinitePlace F, Real.log (w (v (b w))) ≤
      ∑ g, logHeight₁ (v g) := by
  obtain ⟨hfin, hle⟩ := sizes F Φ v a b
  have aux_sym_2101 : ∀ r : ℝ, Real.log r ≤ Real.posLog r := fun r => show Real.log r ≤ max 0 (Real.log r) from le_max_right _ _
  refine le_trans (add_le_add ?_ ?_) hle
  · exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (aux_sym_2101 _) (Nat.cast_nonneg _)
  · exact finsum_le_finsum (place_log_of_number_field_lem v aux_sym_6589 b) hfin fun w => aux_sym_2101 _

theorem aux_lem_11326 : auxDef_5884 := by
  intro family cover sizes product γ Φ B _ _ _ s 𝓜 I aux_sym_6193 hcomp n k hn C
  obtain ⟨D', hD'⟩ := family γ Φ B s 𝓜 I aux_sym_6193 hcomp n hn
  obtain ⟨e, he⟩ := hD' k (⌈(D' : ℝ) * Fintype.card Φ * max C 0⌉₊ + 1)
  set aux_sym_9569 : ℕ := ⌈(D' : ℝ) * Fintype.card Φ * max C 0⌉₊ + 1 with h_step_49048
  refine ⟨e, fun 𝒞 l D p₀ d C' h𝒞 h_step_39156 r hr => ?_⟩
  have : Fintype 𝒞 := h𝒞.fintype
  obtain ⟨𝒜, h_step_31211, aux_sym_9179, h_step_26073⟩ :=
    cover γ Φ B s 𝓜 𝒞 (fun f => { f.1 with N := aux_sym_9569 * f.1.N }) (aux_sym_9569 * l) (aux_sym_9569 * D + D')
  have h_step_3908 : 𝒜.AuxNs664 I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, h_step_38679, h_step_33536, hR₀⟩ := h_step_39156 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, aux_sym_8921, h_step_36098, hA⟩ := he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ h_step_38679 h_step_33536
    have hR : ∀ (i : Fin m) (f : 𝒞), ∃ R, R ∈ submoduleDef_45 p _ _ 1 e ∧
        aux_sym_371.AuxNs781 𝓜 { f.1 with N := aux_sym_9569 * f.1.N } (aux_sym_9569 * l) (aux_sym_9569 * D + D') p n c (Q i) R := by
      intro i f
      obtain ⟨R₀, h_step_21281, h_step_41829⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ h_step_21281 h_step_41829
    choose R h_step_52087 h_step_50592 using hR
    refine ⟨m, Q, A, R, h, hh, aux_sym_8921, h_step_36098, fun i => ⟨aux_sym_3449 (hA i).1 ?_, fun f => ⟨aux_sym_3449 (h_step_52087 i f) ?_,
      aux_sym_9179 p n c f (Q i) (R i f) (h_step_50592 i f)⟩⟩⟩ <;> exact Nat.cast_le.2 (le_max_left _ _)
  obtain ⟨ρ, hρ, h_step_48339⟩ := product γ (Fin s) Bool (AuxStruct14 Φ s) 𝒞 𝒜 I n (max e p₀) e d trivial hn (h_step_31211 I aux_sym_6193) h_step_3908
    1 one_pos (max (max C C') 0) r hr
  refine ⟨ρ, hρ, ?_⟩
  intro F _ _ hd J c t ϑ v u a b hdisc hc hcg aux_sym_4395 aux_sym_6589 hu hdl hW h_step_16731 ha hb horder
  have aux_sym_5952 : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    have h3 : 0 < ρ * J := by linarith
    exact (pos_of_mul_pos_right h3 hρ.le).le
  have aux_sym_6653 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, aux_sym_5102, -, -⟩ := aux_sym_6193 F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW h_step_16731
  have aux_sym_10642 : ∀ g, v g ≠ 0 := fun g h0 => by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have h_step_9876 : ∀ (κ : aux_sym_371 Φ B s) (l₀ D₀ : ℕ), κ.aux_sym_5421 𝓜 l₀ D₀ v u ≠ 0 := fun κ l₀ D₀ =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (aux_sym_10642 _)) (pow_ne_zero _ (aux_sym_10642 _))) (Units.ne_zero _)
  obtain ⟨hD0, h_step_30850, hz, hβ⟩ := h_step_26073 F c t ϑ v u hdl hW h_step_16731
  have hle : ∀ x : ℝ, x ≤ max (max C C') 0 → x * J ≤ max (max C C') 0 * J := fun x hx =>
    mul_le_mul_of_nonneg_right hx aux_sym_5952
  let a' : InfinitePlace F → 𝒞 := fun w => ⟨a w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w => ⟨b w, (hb w).1⟩
  have h_step_55675 : (fun f : 𝒞 => mvpolyPolyEvalDef_14 c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      aux_sym_636 c (Sum.elim t fun j => (u j : F)) 𝒜.D) =
      fun f : 𝒞 => f.1.aux_sym_5421 𝓜 l D v u ^ aux_sym_9569 * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [aux_sym_371.aux_sym_5421, Units.val_pow_eq_pow_val]
    ring
  have hsum := eq_of_number_field_place_lem_15 (fun f : 𝒞 => f.1.aux_sym_5421 𝓜 l D v u) (fun f : 𝒞 => v f.1.top)
    (fun f => h_step_9876 _ _ _) (fun f => aux_sym_10642 _) aux_sym_9569 D' a' b'
  have hS : numberFieldPlaceLogDef_2 (fun f : 𝒞 => f.1.aux_sym_5421 𝓜 l D v u) a' b' =
      numberFieldPlaceLogDef_2 (fun κ : aux_sym_371 Φ B s => κ.aux_sym_5421 𝓜 l D v u) a b := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ numberFieldPlaceLogDef_2 (fun f : 𝒞 => v f.1.top) a' b' := by
    have := place_log_le_of_number_field_lem_6 sizes v aux_sym_10642 (fun w => (a w).top) (fun w => (b w).top)
    show -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w).top)) +
      ∑ᶠ w : FinitePlace F, Real.log (w (v (b w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ Fintype.card Φ * (d * (max C 0 * J)) := by
    have hg : ∀ g, logHeight₁ (v g) ≤ d * (max C 0 * J) := fun g => by
      have h1 := aux_sym_6589 g
      rw [aux_sym_4157.ht, hd, div_le_iff₀ aux_sym_6653] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) aux_sym_5952
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 aux_sym_6653.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) := Finset.sum_le_sum fun g _ => hg g
      _ = Fintype.card Φ * (d * (max C 0 * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_38512 : (D' : ℝ) * Fintype.card Φ * max C 0 + 1 ≤ aux_sym_9569 := by
    rw [h_step_49048]; push_cast; linarith [Nat.le_ceil ((D' : ℝ) * Fintype.card Φ * max C 0)]
  have h_step_26621 : 1 * J ≤ numberFieldPlaceLogDef_2 (fun f : 𝒞 => mvpolyPolyEvalDef_14 c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      aux_sym_636 c (Sum.elim t fun j => (u j : F)) 𝒜.D) a' b' := by
    rw [h_step_55675, hsum, hS]
    have h_step_11957 : 0 ≤ (d : ℝ) * J := mul_nonneg aux_sym_6653.le aux_sym_5952
    have h1 : (aux_sym_9569 : ℝ) * (d * J) ≤ aux_sym_9569 * numberFieldPlaceLogDef_2 (fun κ : aux_sym_371 Φ B s => κ.aux_sym_5421 𝓜 l D v u) a b :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * numberFieldPlaceLogDef_2 (fun f : 𝒞 => v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (Fintype.card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * Fintype.card Φ * max C 0 + 1) * (d * J) ≤ aux_sym_9569 * (d * J) :=
      mul_le_mul_of_nonneg_right h_step_38512 h_step_11957
    have hdn : 0 < d := by exact_mod_cast aux_sym_6653
    have aux_sym_1538 : (1 : ℝ) ≤ d := by exact_mod_cast hdn
    have h5 : J ≤ d * J := le_mul_of_one_le_left aux_sym_5952 aux_sym_1538
    linarith
  exact h_step_48339 F hd J c (Sum.elim t fun j => (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i => match i with
      | .inl i => by
        show ht (t i) ≤ _
        rw [← aux_sym_5102 i]
        exact (aux_sym_6589 _).trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (aux_sym_4395.trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))) hD0 h_step_30850
    (fun f h0 => h_step_9876 _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i => by rw [hz (b' w) i]; exact (hb w).2 i) (fun w i => by rw [hz (a' w) i]; exact (ha w).2 i) h_step_26621

end aux_sym_5167.V.aux_sym_286
