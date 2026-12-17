import Proofs.WittVector.WittMvpolyPoly61
import Proofs.NumberField.NumberFieldPlaceFinrank54
import Proofs.WittVector.WittMvpolyPoly56
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomEq4
import Proofs.WittVector.WittNumberFieldPlace14

noncomputable section

namespace aux_sym_4781.aux_sym_5681

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 NumberField Module _root_.aux_sym_4157 Height

private theorem place_log_of_number_field_lem {F φ : Type} [Field F] [NumberField F]
    [Finite φ] (x : φ → F) (hx : ∀ f, x f ≠ 0) (b : FinitePlace F → φ) :
    (Function.support fun w : FinitePlace F ↦ Real.log (w (x (b w)))).Finite := by
  refine (Set.finite_iUnion (f := fun f ↦ Function.mulSupport fun w : FinitePlace F ↦ w (x f))
    fun f ↦ FinitePlace.hasFiniteMulSupport (hx f)).subset fun w hw ↦ Set.mem_iUnion.2 ⟨b w, ?_⟩
  rw [Function.mem_support] at hw
  rw [Function.mem_mulSupport]
  intro h1
  exact hw (by rw [h1, Real.log_one])

theorem eq_of_number_field_place_lem_15 {F φ : Type} [Field F] [NumberField F] [Finite φ]
    (x y : φ → F) (hx : ∀ f, x f ≠ 0) (hy : ∀ f, y f ≠ 0) (m k : ℕ) (a : InfinitePlace F → φ)
    (b : FinitePlace F → φ) :
    numberFieldPlaceLogDef_2 (fun f ↦ x f ^ m * y f ^ k) a b = m * numberFieldPlaceLogDef_2 x a b + k * numberFieldPlaceLogDef_2 y a b := by
  have key (r t : ℝ) (hr : r ≠ 0) (ht : t ≠ 0) :
      Real.log (r ^ m * t ^ k) = m * Real.log r + k * Real.log t := by
    rw [Real.log_mul (pow_ne_zero _ hr) (pow_ne_zero _ ht), Real.log_pow, Real.log_pow]
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v) ^ m * y (a v) ^ k)) =
      m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v))) +
        k * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (y (a v))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_mul, map_pow, map_pow, key _ _ (InfinitePlace.pos_iff.2 (hx _)).ne'
      (InfinitePlace.pos_iff.2 (hy _)).ne']
    ring
  have hs (z : φ → F) (c : ℝ) (hz : ∀ f, z f ≠ 0) :
      (Function.support fun w : FinitePlace F ↦ c * Real.log (w (z (b w)))).Finite :=
    (place_log_of_number_field_lem z hz b).subset fun w hw ↦ by
      rw [Function.mem_support] at hw ⊢
      exact right_ne_zero_of_mul hw
  have e2 : ∑ᶠ w : FinitePlace F, Real.log (w (x (b w) ^ m * y (b w) ^ k)) =
      m * ∑ᶠ w : FinitePlace F, Real.log (w (x (b w))) +
        k * ∑ᶠ w : FinitePlace F, Real.log (w (y (b w))) := by
    rw [mul_finsum, mul_finsum, ← finsum_add_distrib (hs x m hx) (hs y k hy)]
    refine finsum_congr fun w ↦ ?_
    rw [map_mul, map_pow, map_pow, key _ _ (FinitePlace.pos_iff.2 (hx _)).ne'
      (FinitePlace.pos_iff.2 (hy _)).ne']
  simp only [numberFieldPlaceLogDef_2]
  rw [e1, e2]
  ring

theorem number_field_place_ne_zero_of_mvpoly_lem_3 (family : AuxNs6637.auxDef_2253)
    (product : mvpolyPolyIdealDef_7 fun _ ↦ True) (γ Φ B : Type) [Finite γ] [Finite Φ] [Finite B]
    (s : ℕ) (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (hI : mvpolyPolyIdealDef_13 𝓜 I) (hI' : mvpolyPolyIdealDef_10 𝓜 I) (n k : ℕ) (hn : 0 < n) (C : ℝ) :
    ∃ e : ℕ, ∀ (𝒞 : Set (AuxNs2085 Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite →
      wittMvpolyIdealDef_13 𝓜 I 𝒞 l D n k p₀ →
      ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
          ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
            (a : InfinitePlace F → AuxNs2085 Φ B s) (b : FinitePlace F → AuxNs2085 Φ B s),
            1 + Real.log |(discr F : ℝ)| ≤ ρ * J → mvpolyIdealAevalDef_2 I c →
            (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
            (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) →
            aux_sym_416 c t 𝓜.dl ≠ 0 → mvpolyPolyEvalDef_8 c t ϑ 𝓜.W = 0 →
            (∀ f, aux_sym_416 c t 𝓜.dl * v f = mvpolyPolyEvalDef_8 c t ϑ (𝓜.el f)) →
            (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).aux_sym_8097 𝓜 v u i) ≤ 1) →
            (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).aux_sym_8097 𝓜 v u i) ≤ 1) →
            d * J ≤ numberFieldPlaceLogDef_2 (fun κ : AuxNs2085 Φ B s ↦ κ.aux_sym_5421 𝓜 l D v u) a b →
            mvpolyDef_267 e (r * J) t := by
  have := Fintype.ofFinite γ
  have := Fintype.ofFinite Φ
  have := Fintype.ofFinite B
  obtain ⟨D', hD'⟩ := family γ Φ B s 𝓜 I hI hI' n hn
  set aux_sym_9569 : ℕ := ⌈(D' : ℝ) * Fintype.card Φ * max C 0⌉₊ + 1 with h_step_49048
  obtain ⟨e, he⟩ := hD' k aux_sym_9569
  refine ⟨e, fun 𝒞 l D p₀ d C' h𝒞 h_step_39156 r hr ↦ ?_⟩
  have : Fintype 𝒞 := h𝒞.fintype
  obtain ⟨𝒜, h_step_31211, aux_sym_9179, h_step_26073⟩ :=
    witt_prime_ne_zero_lem_2 γ Φ B s 𝓜 𝒞 (fun f ↦ { f.1 with N := aux_sym_9569 * f.1.N }) (aux_sym_9569 * l) (aux_sym_9569 * D + D')
  have h_step_3908 : 𝒜.AuxNs664 I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, h_step_38679, h_step_33536, hR₀⟩ := h_step_39156 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, aux_sym_8921, h_step_36098, hA⟩ :=
      he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ h_step_38679 h_step_33536
    have hR (i : Fin m) (f : 𝒞) : ∃ R, R ∈ submoduleDef_45 p _ _ 1 e ∧
        AuxNs2085.AuxNs781 𝓜 { f.1 with N := aux_sym_9569 * f.1.N } (aux_sym_9569 * l) (aux_sym_9569 * D + D') p n c (Q i) R := by
      obtain ⟨R₀, h_step_21281, h_step_41829⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ h_step_21281 h_step_41829
    choose R h_step_52087 h_step_50592 using hR
    refine ⟨m, Q, A, R, h, hh, aux_sym_8921, h_step_36098, fun i ↦ ⟨aux_sym_9450.aux_sym_3449 (hA i).1 ?_,
      fun f ↦ ⟨aux_sym_9450.aux_sym_3449 (h_step_52087 i f) ?_,
        aux_sym_9179 p n c f (Q i) (R i f) (h_step_50592 i f)⟩⟩⟩ <;>
      exact Nat.cast_le.2 (le_max_left _ _)
  obtain ⟨ρ, hρ, h_step_48339⟩ := product γ (Fin s) Bool (AuxStruct14 Φ s) 𝒞 𝒜 I n (max e p₀) e d trivial hn
    (h_step_31211 I hI) h_step_3908 1 one_pos (max (max C C') 0) r hr
  refine ⟨ρ, hρ, ?_⟩
  intro F _ _ hd J c t ϑ v u a b hdisc hc hcg aux_sym_4395 aux_sym_6589 hu hdl hW h_step_16731 ha hb horder
  have aux_sym_5952 : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    have h3 : 0 < ρ * J := by linarith
    exact (pos_of_mul_pos_right h3 hρ.le).le
  have aux_sym_6653 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, aux_sym_5102, -, -⟩ := hI F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW h_step_16731
  have aux_sym_10642 (g : Φ) : v g ≠ 0 := fun h0 ↦ by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have h_step_9876 (κ : AuxNs2085 Φ B s) (l₀ D₀ : ℕ) : κ.aux_sym_5421 𝓜 l₀ D₀ v u ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (aux_sym_10642 _)) (pow_ne_zero _ (aux_sym_10642 _))) (Units.ne_zero _)
  obtain ⟨hD0, h_step_30850, hz, hβ⟩ := h_step_26073 F c t ϑ v u hdl hW h_step_16731
  have hle (x : ℝ) (hx : x ≤ max (max C C') 0) : x * J ≤ max (max C C') 0 * J :=
    mul_le_mul_of_nonneg_right hx aux_sym_5952
  let a' : InfinitePlace F → 𝒞 := fun w ↦ ⟨a w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w ↦ ⟨b w, (hb w).1⟩
  have h_step_55675 : (fun f : 𝒞 ↦ mvpolyPolyEvalDef_8 c (Sum.elim t fun j ↦ (u j : F)) ϑ (𝒜.β f) /
      aux_sym_416 c (Sum.elim t fun j ↦ (u j : F)) 𝒜.D) =
      fun f : 𝒞 ↦ f.1.aux_sym_5421 𝓜 l D v u ^ aux_sym_9569 * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [AuxNs2085.aux_sym_5421, Units.val_pow_eq_pow_val]
    ring
  have hsum := eq_of_number_field_place_lem_15 (fun f : 𝒞 ↦ f.1.aux_sym_5421 𝓜 l D v u) (fun f : 𝒞 ↦ v f.1.top)
    (fun f ↦ h_step_9876 _ _ _) (fun f ↦ aux_sym_10642 _) aux_sym_9569 D' a' b'
  have hS : numberFieldPlaceLogDef_2 (fun f : 𝒞 ↦ f.1.aux_sym_5421 𝓜 l D v u) a' b' =
      numberFieldPlaceLogDef_2 (fun κ : AuxNs2085 Φ B s ↦ κ.aux_sym_5421 𝓜 l D v u) a b := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ numberFieldPlaceLogDef_2 (fun f : 𝒞 ↦ v f.1.top) a' b' := by
    have := AuxNs2209.place_log_le_of_number_field_lem_6 v aux_sym_10642 (fun w ↦ (a w).top) (fun w ↦ (b w).top)
    change -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) *
      Real.log (w (v (a w).top)) + ∑ᶠ w : FinitePlace F, Real.log (w (v (b w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ Fintype.card Φ * (d * (max C 0 * J)) := by
    have hg (g : Φ) : logHeight₁ (v g) ≤ d * (max C 0 * J) := by
      have h1 := aux_sym_6589 g
      rw [aux_sym_4157.ht, hd, div_le_iff₀ aux_sym_6653] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) aux_sym_5952
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 aux_sym_6653.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) :=
          Finset.sum_le_sum fun g _ ↦ hg g
      _ = Fintype.card Φ * (d * (max C 0 * J)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_38512 : (D' : ℝ) * Fintype.card Φ * max C 0 + 1 ≤ aux_sym_9569 := by
    rw [h_step_49048]; push_cast; linarith [Nat.le_ceil ((D' : ℝ) * Fintype.card Φ * max C 0)]
  have h_step_26621 : 1 * J ≤ numberFieldPlaceLogDef_2 (fun f : 𝒞 ↦ mvpolyPolyEvalDef_8 c (Sum.elim t fun j ↦ (u j : F)) ϑ
      (𝒜.β f) / aux_sym_416 c (Sum.elim t fun j ↦ (u j : F)) 𝒜.D) a' b' := by
    rw [h_step_55675, hsum, hS]
    have h_step_11957 : 0 ≤ (d : ℝ) * J := mul_nonneg aux_sym_6653.le aux_sym_5952
    have h1 : (aux_sym_9569 : ℝ) * (d * J) ≤
        aux_sym_9569 * numberFieldPlaceLogDef_2 (fun κ : AuxNs2085 Φ B s ↦ κ.aux_sym_5421 𝓜 l D v u) a b :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * numberFieldPlaceLogDef_2 (fun f : 𝒞 ↦ v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (Fintype.card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * Fintype.card Φ * max C 0 + 1) * (d * J) ≤ aux_sym_9569 * (d * J) :=
      mul_le_mul_of_nonneg_right h_step_38512 h_step_11957
    have aux_sym_1538 : (1 : ℝ) ≤ d := by exact_mod_cast (show 0 < d by exact_mod_cast aux_sym_6653)
    have h5 : J ≤ d * J := le_mul_of_one_le_left aux_sym_5952 aux_sym_1538
    linarith
  exact h_step_48339 F hd J c (Sum.elim t fun j ↦ (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i ↦ match i with
      | .inl i => by
        change ht (t i) ≤ _
        rw [← aux_sym_5102 i]
        exact (aux_sym_6589 _).trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (aux_sym_4395.trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))) hD0 h_step_30850
    (fun f h0 ↦ h_step_9876 _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i ↦ by rw [hz (b' w) i]; exact (hb w).2 i)
    (fun w i ↦ by rw [hz (a' w) i]; exact (ha w).2 i) h_step_26621

end aux_sym_4781.aux_sym_5681

end
