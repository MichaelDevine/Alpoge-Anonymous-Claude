import Proofs.Derivation.DerivationMvpolyMatrix86
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly144
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix58
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2880
open Matrix Complex aux_sym_9078 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ} {X : Type}

abbrev aux_sym_8800 (g M : ℕ) := MvPolynomial (Option (Fin 4 × aux_sym_6119 g M)) ℚ
def aux_sym_7179 (τ : aux_sym_3628 g) (c₀ : aux_sym_6119 g M) (𝒟 : aux_sym_6119 g M → aux_sym_6119 g M → aux_sym_6119 g M → aux_sym_8800 g M) (W : aux_sym_6119 g M → aux_sym_8800 g M) : Prop :=
  ∀ c₁ z v, aux_sym_3795 M τ c₁ z ≠ 0 → (∀ c, aux_decl_452 M τ c₁ z v c =
    ∑ b, aeval (aux_sym_5827 (aux_sym_9820 M) (aux_sym_177 M c₀ τ) 0 fun e => aux_sym_3795 M τ e z / aux_sym_3795 M τ c₁ z) (𝒟 c₁ c b) * aux_decl_452 M τ c₀ 0 v b) ∧
    aux_decl_328 M τ c₁ z v - aux_decl_328 M τ c₀ 0 v = aeval (aux_sym_5827 (aux_sym_9820 M) (aux_sym_177 M c₀ τ) (aux_decl_452 M τ c₀ 0 v) fun e => aux_sym_3795 M τ e z / aux_sym_3795 M τ c₁ z) (W c₁)
theorem prod_eq_of_complex_sum_lem {ι : Type} [Fintype ι] (a : ι → ℂ) (e : ι → ℤ) (h : ∑ o, e o = 0) {n : ℂ} (hn : n ≠ 0) :
    ∏ o, (a o / n) ^ e o = ∏ o, a o ^ e o := by
  classical
  have : ∀ t : Finset ι, ∏ o ∈ t, n ^ e o = n ^ ∑ o ∈ t, e o := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hn, ih]
  simp only [div_zpow, Finset.prod_div_distrib, this, h, zpow_zero, div_one]
theorem sum_eq_lem_3 {ι A : Type} [Fintype ι] [CommRing A] (e : ι → ℤ) (h : ∑ o, e o = 0) (a : ι → A) (b : A) :
    ∑ o, (e o : A) * (a o - b) = ∑ o, (e o : A) * a o := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Int.cast_sum, h, Int.cast_zero, zero_mul, sub_zero]
theorem eq_of_complex_lem_179 {𝒰 : Ultrafilter ℕ} (a : ℕ → ℂ) : aux_sym_157 𝒰 a⁻¹ = (aux_sym_157 𝒰 a)⁻¹ := rfl
theorem eq_of_complex_lem_569 {𝒰 : Ultrafilter ℕ} (x : ℕ → ℂ) (n : ℤ) : aux_sym_157 𝒰 (x ^ n) = aux_sym_157 𝒰 x ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, eq_of_complex_lem_179, map_pow]
theorem ne_zero_of_complex_lem_71 {𝒰 : Ultrafilter ℕ} {a : ℕ → ℂ} (h : ∀ m, a m ≠ 0) : aux_sym_157 𝒰 a ≠ 0 := fun e =>
  let ⟨m, hm⟩ := (Germ.coe_eq.1 e).exists
  h m hm
theorem sum_eq_of_complex_lem_11 {𝒰 : Ultrafilter ℕ} {ι : Type} [Fintype ι] (a b : ι → ℕ → ℂ) :
    aux_sym_157 𝒰 (fun m => ∑ i, a i m * b i m) = ∑ i, aux_sym_157 𝒰 (a i) * aux_sym_157 𝒰 (b i) := by
  simp only [← map_mul, ← map_sum]
  exact congrArg _ (funext fun m => (Finset.sum_apply m _ fun i => a i * b i).symm)
theorem sum_eq_of_complex_lem_35 {𝒰 : Ultrafilter ℕ} {ι : Type} [Fintype ι] (e : ι → ℤ) (b : ι → ℕ → ℂ) :
    aux_sym_157 𝒰 (fun m => ∑ i, e i * b i m) = ∑ i, e i * aux_sym_157 𝒰 (b i) :=
  (sum_eq_of_complex_lem_11 (fun i => (e i : ℕ → ℂ)) b).trans (by simp only [map_intCast])
theorem aeval_of_mvpoly_complex_lem_8 {𝒰 : Ultrafilter ℕ} {C : Type} (ζ : ℕ → ℂ) (u p q : ℕ → C → ℂ) (P : MvPolynomial (Option (Fin 4 × C)) ℚ) :
    aux_sym_157 𝒰 (fun m => aeval (aux_sym_5827 (ζ m) (u m) (p m) (q m)) P) =
      aeval (aux_sym_5827 (aux_sym_157 𝒰 ζ) (fun c => aux_sym_157 𝒰 (u · c)) (fun c => aux_sym_157 𝒰 (p · c)) fun c => aux_sym_157 𝒰 (q · c)) P := by
  rw [← aux_eq_lem_12172 (aux_sym_157 𝒰) eq_of_complex_lem_179, ← aeval_eq_of_mvpoly_complex_lem_17]
  exact congrArg _ (funext fun m => congrArg (aeval · P) (aux_eq_lem_12172 (fun a : ℕ → ℂ => a m) (fun _ => rfl) ζ
    (fun c m => u m c) (fun c m => p m c) fun c m => q m c).symm)
theorem mem_of_derivation_subfield_lem_2 {𝒰 : Ultrafilter ℕ} {F : Subfield (Germ (𝒰 : Filter ℕ) ℂ)}
    {δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)} {C : Type} {ζ : ℂ} {u p : ℕ → C → ℂ}
    {q : ℂ → ℕ → C → ℂ} (a : δ (aux_sym_157 𝒰 fun _ => ζ) = 0) (b : ∀ c, δ (aux_sym_157 𝒰 (u · c)) = 0 ∧ δ (aux_sym_157 𝒰 (u · c))⁻¹ = 0)
    (c : ∀ c, δ (aux_sym_157 𝒰 (p · c)) = 0) (d : ∀ c, (fun s m => q s m c) ∈ aux_sym_1065 δ) (i) :
    (fun s m => aux_sym_5827 ζ (u m) (p m) (q s m) i) ∈ aux_sym_1065 δ := by
  rcases i with _ | ⟨i, e⟩
  · exact (of_complex_lem_259 a :)
  · fin_cases i
    exacts [(of_complex_lem_259 (b e).1 :), (of_complex_lem_259 (a := (u · e)⁻¹) (b e).2 :), (of_complex_lem_259 (c e) :), d e]

variable {S : AuxNs2700} [Fintype X]
structure aux_sym_6097 (D : AuxStruct249 S (aux_sym_6554 r) (aux_sym_6119 g M) X) (T : ℕ → aux_sym_3628 (g + r)) (𝒟 : aux_sym_6119 g M → aux_sym_6119 g M → aux_sym_6119 g M → aux_sym_8800 g M) : Prop where
  mem : ∀ m, T m ∈ aux_sym_10858 g r
  ne : ∀ m o, aux_sym_2832.co M (T m) (o, D.c₀ o) ≠ 0
  x : ∀ o c m, (D.x o c m : ℂ) = aux_sym_10007 D.c₀ D.e (T m) (.inl (o, c))
  l : ∀ χ m, (D.l χ m : ℂ) = aux_sym_10007 D.c₀ D.e (T m) (.inr χ)
  sum : ∀ χ, ∑ o, D.e χ o = 0
  ζ : ∀ m, (D.ζ m : ℂ) = aux_sym_9820 M
  u : ∀ c m, (D.u c m : ℂ) = aux_sym_177 M (D.c₀ none) (aux_sym_358 (T m)) c
  A : ∀ m o w b, aux_decl_452 M (aux_sym_358 (T m)) (D.c₀ none) 0 w b = ∑ c, D.A o b c m * aux_decl_452 M (aux_sym_358 (T m)) (D.c₀ o) (aux_sym_2814 (T m) o) w c
  aux_sym_7230 : ∀ m, aux_sym_7179 (aux_sym_358 (T m)) (D.c₀ none) 𝒟 D.W
  aux_sym_2745 : aux_sym_8122 S D.ζ ∈ D.k₀ ∧ ∀ c, aux_sym_8122 S (D.u c) ∈ D.k₀
def aux_sym_3127 {D : AuxStruct249 S (aux_sym_6554 r) (aux_sym_6119 g M) X} (T : ℕ → aux_sym_3628 (g + r)) (δ : D.aux_sym_1806) (Δ : ℕ → aux_sym_3628 (g + r)) : Prop :=
  (∀ m, (Δ m).IsSymm ∧ aux_sym_358 (Δ m) = 0) ∧ ∀ j j' : aux_sym_3063 g r M, (∀ m, aux_sym_2832.co M (T m) j' ≠ 0) →
    (fun s m => aux_sym_2832.co M (aux_sym_8474 (T m) (Δ m) 0 s) j / aux_sym_2832.co M (aux_sym_8474 (T m) (Δ m) 0 s) j') ∈ aux_sym_1065 δ
def derivationComplexDerivDef_4 (g M : ℕ) : Prop := ∀ r (𝒰 : Ultrafilter ℕ) (T : ℕ → aux_sym_3628 (g + r)) (h_step_9706 : ℕ → aux_sym_3063 g r M × aux_sym_3063 g r M → ℂ)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)), (∀ m, T m ∈ aux_sym_10858 g r) →
  (∀ j, δ (fun m => aux_sym_638 (aux_sym_2832.co M (T m)) j : ℕ → ℂ) = (fun m => h_step_9706 m j : ℕ → ℂ)) →
  (∀ c c' m, h_step_9706 m ((none, c), (none, c')) = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∃ Δ : aux_sym_3628 (g + r), Δ.IsSymm ∧ aux_sym_358 Δ = 0 ∧
    ∀ j, aux_sym_2832.co M (T m) j.2 ≠ 0 → HasDerivAt (fun s : ℂ => aux_sym_638 (aux_sym_2832.co M (T m + s • Δ)) j) (h_step_9706 m j) 0
theorem aux_sym_3134 {z : aux_sym_5734 S} {f : ℕ → ℂ} (h : ∀ m, (z m : ℂ) = f m) : aux_sym_8122 S z = aux_sym_157 S.𝒰 f := congrArg (aux_sym_157 S.𝒰) (funext h)
def aux_sym_2217 (M : ℕ) (T Δ : aux_sym_3628 (g + r)) (c : aux_sym_6119 g M) (o : aux_sym_6554 r) (a s : ℂ) : ℂ :=
  aux_sym_6270 M (aux_sym_358 T) c (aux_sym_2814 T o) (aux_sym_2814 Δ o) s + 2 * Real.pi * I * (aux_decl_238 Δ o + 2 * s * a)
theorem deriv_of_complex_lem_18 {T Δ : aux_sym_3628 (g + r)} {S : aux_sym_3628 r} (hT : T ∈ aux_sym_10858 g r) (hΔ : Δ.IsSymm ∧ aux_sym_358 Δ = 0) (hS : S.IsSymm) {s : ℂ}
    {o : aux_sym_6554 r} {c : aux_sym_6119 g M} (h : aux_sym_3795 M (aux_sym_358 T) c (aux_sym_2814 T o + s • aux_sym_2814 Δ o) ≠ 0) :
    HasDerivAt (fun s => aux_sym_2832.co M (aux_sym_8474 T Δ S s) (o, c)) (aux_sym_2832.co M (aux_sym_8474 T Δ S s) (o, c) * aux_sym_2217 M T Δ c o (aux_sym_154 S o) s) s := by
  simp only [fun s => (aux_lem_11520 (M := M) hT hΔ.1 hΔ.2 hS s).2]
  exact complex_deriv_lem_112 hT.2 _ _ h _ _ _
theorem of_complex_lem_960 {T Δ : aux_sym_3628 (g + r)} {S : aux_sym_3628 r} (hT : T ∈ aux_sym_10858 g r) (hΔ : Δ.IsSymm ∧ aux_sym_358 Δ = 0) (hS : S.IsSymm) (s : ℂ)
    (o : aux_sym_6554 r) (c c' : aux_sym_6119 g M) : aux_sym_2832.co M (aux_sym_8474 T Δ S s) (o, c) / aux_sym_2832.co M (aux_sym_8474 T Δ S s) (o, c') =
      aux_sym_3795 M (aux_sym_358 T) c (aux_sym_2814 T o + s • aux_sym_2814 Δ o) / aux_sym_3795 M (aux_sym_358 T) c' (aux_sym_2814 T o + s • aux_sym_2814 Δ o) := by
  rw [(aux_lem_11520 hT hΔ.1 hΔ.2 hS s).2, (aux_lem_11520 hT hΔ.1 hΔ.2 hS s).2, mul_div_mul_right _ _ (AuxNs6879.aux_ne_zero_lem_866 _)]

namespace aux_sym_6097
variable {D : AuxStruct249 S (aux_sym_6554 r) (aux_sym_6119 g M) X} {T : ℕ → aux_sym_3628 (g + r)} {𝒟 : aux_sym_6119 g M → aux_sym_6119 g M → aux_sym_6119 g M → aux_sym_8800 g M} (L : aux_sym_6097 D T 𝒟)
include L
theorem aux_lem_10015 {m o} {c : aux_sym_6119 g M} : aux_sym_3795 M (aux_sym_358 (T m)) c (aux_sym_2814 (T m) o) ≠ 0 ↔ aux_sym_2832.co M (T m) (o, c) ≠ 0 := by
  rw [aux_sym_2649 (L.mem m).1, mul_ne_zero_iff_right (AuxNs6879.aux_ne_zero_lem_866 _)]
theorem aux_lem_364 {m o} {c : aux_sym_6119 g M} : D.x o c m ≠ 0 ↔ aux_sym_2832.co M (T m) (o, c) ≠ 0 := by
  rw [← div_ne_zero_iff.trans (and_iff_left (L.ne m o)), ← show _ = _ / _ from L.x o c m]
  exact ZeroMemClass.coe_eq_zero.not.symm
theorem aux_sym_8103 (o c c' m) : ((D.x o c' m / D.x o c m : S.k m) : ℂ) = aux_sym_2832.co M (T m) (o, c') / aux_sym_2832.co M (T m) (o, c) :=
  (map_div₀ (algebraMap (S.k m) ℂ) _ _).trans
    ((congrArg₂ (· / ·) (L.x o c' m) (L.x o c m)).trans (div_div_div_cancel_right₀ (L.ne m o) _ _))
theorem complex_lem_291 (o c c' m) : ((D.x o c' m / D.x o c m : S.k m) : ℂ) =
    aux_sym_3795 M (aux_sym_358 (T m)) c' (aux_sym_2814 (T m) o) / aux_sym_3795 M (aux_sym_358 (T m)) c (aux_sym_2814 (T m) o) := by
  rw [L.aux_sym_8103, aux_sym_2649 (L.mem m).1, aux_sym_2649 (L.mem m).1, mul_div_mul_right _ _ (AuxNs6879.aux_ne_zero_lem_866 _)]
theorem aux_sym_62 (o) : D.x o (D.c₀ o) = 1 := funext fun m => Subtype.ext ((L.x o _ m).trans (div_self (L.ne m o)))
theorem aux_lem_429 (o c) : D.x o c / D.x o (D.c₀ o) = D.x o c := by rw [L.aux_sym_62, div_one]
theorem aux_decl_35 (tan : derivationComplexDerivDef_4 g M) (δ : D.aux_sym_1806) : ∃ Δ, aux_sym_3127 T δ Δ := by
  have h1 : ∀ j : aux_sym_3063 g r M × aux_sym_3063 g r M, ∃ d : ℕ → ℂ, δ (aux_sym_157 S.𝒰 fun m => aux_sym_638 (aux_sym_2832.co M (T m)) j) = aux_sym_157 S.𝒰 d ∧
      (j.1.1 = none → j.2.1 = none → d = 0) := fun j => by
    by_cases h : j.1.1 = none ∧ j.2.1 = none
    · obtain ⟨⟨o, c⟩, o', c'⟩ := j
      obtain ⟨rfl, rfl⟩ : o = none ∧ o' = none := h
      refine ⟨0, (AuxStruct249.aux_sym_5653 δ ?_).trans (map_zero _).symm, fun _ _ => rfl⟩
      rw [← aux_sym_3134 (z := D.u c / D.u c') fun m => ?_, aux_eq_lem_16217]
      · exact div_mem (L.aux_sym_2745.2 c) (L.aux_sym_2745.2 c')
      · have := L.ne m none
        rw [aux_sym_638, aux_eq_lem_8891 (L.mem m).1, aux_eq_lem_8891 (L.mem m).1]
        rw [aux_eq_lem_8891 (L.mem m).1] at this
        exact (map_div₀ (algebraMap (S.k m) ℂ) _ _).trans
          ((congrArg₂ (· / ·) (L.u c m) (L.u c' m)).trans (div_div_div_cancel_right₀ this _ _))
    · obtain ⟨d, hd⟩ := Quot.exists_rep (δ (aux_sym_157 S.𝒰 fun m => aux_sym_638 (aux_sym_2832.co M (T m)) j))
      exact ⟨d, hd.symm, fun a b => absurd ⟨a, b⟩ h⟩
  choose d h1 h2 using h1
  obtain ⟨Δ, a, b⟩ := eventually_filter_exists_lem_3 (P := fun Δ : aux_sym_3628 (g + r) => Δ.IsSymm ∧ aux_sym_358 Δ = 0)
    ((tan r S.𝒰 T (fun m j => d j m) (δ.restrictScalars ℤ) L.mem h1 fun c c' m => congrFun (h2 _ rfl rfl) m).mono
      fun m ⟨Δ, p, q, t⟩ => ⟨Δ, ⟨p, q⟩, t⟩)
  refine ⟨Δ, a, fun j j' hj => ⟨d (j, j'), ?_, b.mono fun m hm => ?_⟩⟩
  · simp only [aux_eq_lem_8306]
    exact h1 (j, j')
  · simp only [eq_of_complex_lem_693]
    exact hm (j, j') (hj m)
variable {δ : D.aux_sym_1806} {Δ : ℕ → aux_sym_3628 (g + r)} (G : aux_sym_3127 T δ Δ)
include G
theorem aux_sym_3920 (o) {c₁ : aux_sym_6119 g M} (h : ∀ m, aux_sym_2832.co M (T m) (o, c₁) ≠ 0) (c) : (fun s m =>
    aux_sym_3795 M (aux_sym_358 (T m)) c (aux_sym_2814 (T m) o + s • aux_sym_2814 (Δ m) o) / aux_sym_3795 M (aux_sym_358 (T m)) c₁ (aux_sym_2814 (T m) o + s • aux_sym_2814 (Δ m) o)) ∈ aux_sym_1065 δ := by
  simpa only [fun m => of_complex_lem_960 (M := M) (L.mem m) (G.1 m) isSymm_zero] using G.2 (o, c) (o, c₁) h
theorem aux_decl_278 (o) {c₁ : aux_sym_6119 g M} (h : ∀ m, aux_sym_2832.co M (T m) (o, c₁) ≠ 0) (c) : δ (aux_sym_8122 S (D.x o c / D.x o c₁)) =
    aux_sym_157 S.𝒰 fun m => aux_decl_452 M (aux_sym_358 (T m)) c₁ (aux_sym_2814 (T m) o) (aux_sym_2814 (Δ m) o) c := by
  have := eq_of_complex_deriv_lem_5 (L.aux_sym_3920 G o h c) (.of_forall fun m => complex_deriv_lem_172 (L.mem m).2 _ _ (s := 0)
    (by rw [zero_smul, add_zero]; exact L.aux_lem_10015.2 (h m)) c)
  simp only [zero_smul, add_zero] at this
  exact (congrArg δ (aux_sym_3134 (L.complex_lem_291 o c₁ c))).trans this
theorem aux_eq_lem_10009 (o c) : δ (aux_sym_8122 S (D.x o c)) = aux_sym_157 S.𝒰 fun m => aux_decl_452 M (aux_sym_358 (T m)) (D.c₀ o) (aux_sym_2814 (T m) o) (aux_sym_2814 (Δ m) o) c := by
  rw [← L.aux_decl_278 G o (L.ne · o), L.aux_lem_429]
theorem aux_sym_165 (o b) : D.aux_sym_1797 δ o b = aux_sym_157 S.𝒰 fun m => aux_decl_452 M (aux_sym_358 (T m)) (D.c₀ none) 0 (aux_sym_2814 (Δ m) o) b := by
  simp only [AuxStruct249.aux_sym_1797, L.aux_eq_lem_10009 G, fun m => L.A m o]
  exact (sum_eq_of_complex_lem_11 (fun c m => (D.A o b c m : ℂ)) _).symm
theorem aux_decl_339 (o) {c : aux_sym_6119 g M} (h : ∀ m, aux_sym_2832.co M (T m) (o, c) ≠ 0) : D.aux_sym_852 δ o c = aux_sym_157 S.𝒰 fun m =>
    aux_decl_328 M (aux_sym_358 (T m)) c (aux_sym_2814 (T m) o) (aux_sym_2814 (Δ m) o) - aux_decl_328 M (aux_sym_358 (T m)) (D.c₀ none) 0 (aux_sym_2814 (Δ m) o) := by
  rw [funext fun m => (L.aux_sym_7230 m c _ (aux_sym_2814 (Δ m) o) (L.aux_lem_10015.2 (h m))).2, aeval_of_mvpoly_complex_lem_8, AuxStruct249.aux_sym_852, aux_sym_3134 L.ζ, funext (L.aux_sym_165 G o),
    funext fun e => aux_sym_3134 (L.u e), funext fun e => aux_sym_3134 (z := D.x o e / D.x o c) (L.complex_lem_291 o c e)]
theorem aux_sym_7167 (o c) : δ (aux_sym_8122 S (D.x o c)) = ∑ b, aeval (aux_sym_5827 (aux_sym_8122 S D.ζ) (fun e => aux_sym_8122 S (D.u e)) (fun _ => 0)
    fun e => aux_sym_8122 S (D.x o e)) (𝒟 (D.c₀ o) c b) * D.aux_sym_1797 δ o b := by
  rw [L.aux_eq_lem_10009 G, funext fun m => (L.aux_sym_7230 m _ _ (aux_sym_2814 (Δ m) o) (L.aux_lem_10015.2 (L.ne m o))).1 c, sum_eq_of_complex_lem_11]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [aeval_of_mvpoly_complex_lem_8, L.aux_sym_165 G, aux_sym_3134 L.ζ, funext fun e => aux_sym_3134 (L.u e),
    funext fun e => (congrArg (aux_sym_8122 S) (L.aux_lem_429 o e)).symm.trans (aux_sym_3134 (L.complex_lem_291 o _ e))]
  rfl
theorem mem_of_complex_lem_190 (o) (p : ℕ → aux_sym_6119 g M → ℂ) (hp : ∀ c, δ (aux_sym_157 S.𝒰 (p · c)) = 0) (i) : (fun s m =>
    aux_sym_5827 (aux_sym_9820 M) (aux_sym_177 M (D.c₀ none) (aux_sym_358 (T m))) (p m) (fun e => aux_sym_3795 M (aux_sym_358 (T m)) e (aux_sym_2814 (T m) o + s • aux_sym_2814 (Δ m) o) /
      aux_sym_3795 M (aux_sym_358 (T m)) (D.c₀ o) (aux_sym_2814 (T m) o + s • aux_sym_2814 (Δ m) o)) i) ∈ aux_sym_1065 δ := by
  have a : aux_sym_157 S.𝒰 (fun _ => aux_sym_9820 M) ∈ D.k₀ := by rw [← aux_sym_3134 L.ζ]; exact L.aux_sym_2745.1
  have b : ∀ e, aux_sym_157 S.𝒰 (fun m => aux_sym_177 M (D.c₀ none) (aux_sym_358 (T m)) e) ∈ D.k₀ := fun e => by
    rw [← aux_sym_3134 (L.u e)]; exact L.aux_sym_2745.2 e
  exact mem_of_derivation_subfield_lem_2 (AuxStruct249.aux_sym_5653 δ a) (fun e => ⟨AuxStruct249.aux_sym_5653 δ (b e), AuxStruct249.aux_sym_5653 δ (inv_mem (b e))⟩) hp (L.aux_sym_3920 G o (L.ne · o)) i
theorem aux_sym_4350 (h0 : ∀ o b, δ (D.aux_sym_1797 δ o b) = 0) (o) {c : aux_sym_6119 g M} (h : ∀ m, aux_sym_2832.co M (T m) (o, c) ≠ 0) :
    δ (D.aux_decl_102 δ (D.x o c)) = D.aux_sym_852 δ o c - D.aux_sym_852 δ o (D.c₀ o) := by
  have t := mul_mem (L.aux_sym_3920 G o h (D.c₀ o)) (sum_mem (t := Finset.univ) fun b _ => mul_mem
    (aeval_mem_of_mvpoly_complex_lem_2 (L.mem_of_complex_lem_190 G o 0 fun _ => map_zero δ) (𝒟 (D.c₀ o) c b)) (of_complex_lem_259 (L.aux_sym_165 G o b ▸ h0 o b)))
  have z : ∀ m {c : aux_sym_6119 g M}, aux_sym_2832.co M (T m) (o, c) ≠ 0 → aux_sym_3795 M (aux_sym_358 (T m)) c (aux_sym_2814 (T m) o + (0 : ℂ) • aux_sym_2814 (Δ m) o) ≠ 0 :=
    fun m c h => by rw [zero_smul, add_zero]; exact L.aux_lem_10015.2 h
  have := eq_of_complex_deriv_lem_5 t (.of_forall fun m => ((deriv_of_complex_lem_34 (L.mem m).2 _ _ (z m (h m))).sub
    (deriv_of_complex_lem_34 (L.mem m).2 _ _ (z m (L.ne m o)))).congr_of_eventuallyEq (by
      filter_upwards [aux_lem_19921 (L.mem m).2 _ (aux_sym_2814 (Δ m) o) (L.aux_lem_10015.2 (h m)),
        aux_lem_19921 (L.mem m).2 _ (aux_sym_2814 (Δ m) o) (L.aux_lem_10015.2 (L.ne m o))] with s a b
      refine Eq.trans ?_ (eq_of_complex_lem_15 (L.mem m).2 _ _ b a)
      simp only [Pi.mul_apply, Finset.sum_apply, inv_div]
      exact congrArg (_ * ·) ((L.aux_sym_7230 m _ _ _ b).1 c).symm))
  rw [L.aux_decl_339 G o h, L.aux_decl_339 G o (L.ne · o), ← map_sub, AuxStruct249.aux_decl_102, L.aux_eq_lem_10009 G, ← L.aux_lem_429 o c,
    aux_sym_3134 (z := D.x o c / D.x o (D.c₀ o)) (L.complex_lem_291 o _ c), ← eq_of_complex_lem_179, ← map_mul]
  refine (congrArg δ (congrArg _ (funext fun m => ?_))).trans (this.trans (congrArg _ (funext fun m => ?_)))
  · simp only [Pi.mul_apply, Finset.sum_apply, Pi.inv_apply, inv_div, zero_smul, add_zero]
    exact congrArg (_ * ·) ((L.aux_sym_7230 m _ _ _ (L.aux_lem_10015.2 (L.ne m o))).1 c)
  · simp only [Pi.sub_apply, zero_smul, add_zero]
    exact (sub_sub_sub_cancel_right _ _ _).symm
theorem aux_decl_102 (χ) : D.aux_decl_102 δ (D.l χ) = ∑ o, D.e χ o * aux_sym_157 S.𝒰 fun m =>
    aux_sym_2217 M (T m) (Δ m) (D.c₀ o) o 0 0 - aux_sym_2217 M (T m) (Δ m) (D.c₀ none) none 0 0 := by
  have e : aux_sym_8122 S (D.l χ) = 1 * ∏ o, aux_sym_157 S.𝒰
      (fun m => aux_sym_2832.co M (T m) (o, D.c₀ o) / aux_sym_2832.co M (T m) (none, D.c₀ none)) ^ D.e χ o := by
    simp only [one_mul, ← eq_of_complex_lem_569, ← map_prod]
    exact aux_sym_3134 fun m => (L.l χ m).trans ((prod_eq_of_complex_sum_lem _ _ (L.sum χ) (L.ne m none)).symm.trans (by rw [Finset.prod_apply]; rfl))
  have n : ∀ o, aux_sym_157 S.𝒰 (fun m => aux_sym_2832.co M (T m) (o, D.c₀ o) / aux_sym_2832.co M (T m) (none, D.c₀ none)) ≠ 0 := fun o =>
    ne_zero_of_complex_lem_71 fun m => div_ne_zero (L.ne m o) (L.ne m none)
  rw [AuxStruct249.aux_decl_102, e, aux_sym_7139 δ _ _ _ n one_ne_zero, δ.map_one_eq_zero, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun o _ => congrArg (_ * ·) ?_
  have a : ∀ m o, HasDerivAt (fun s => aux_sym_2832.co M (aux_sym_8474 (T m) (Δ m) 0 s) (o, D.c₀ o)) _ 0 := fun m o =>
    deriv_of_complex_lem_18 (L.mem m) (G.1 m) isSymm_zero (by rw [zero_smul, add_zero]; exact L.aux_lem_10015.2 (L.ne m o))
  have := eq_of_complex_deriv_lem_5 (G.2 (o, D.c₀ o) (none, D.c₀ none) (L.ne · none))
    (.of_forall fun m => (a m o).div (a m none) (by rw [aux_eq_lem_8306]; exact L.ne m none))
  simp only [aux_eq_lem_8306] at this
  rw [this, inv_mul_eq_iff_eq_mul₀ (n o), ← map_mul]
  refine congrArg _ (funext fun m => ?_)
  have := L.ne m none
  simp only [Pi.mul_apply, aux_sym_2217, mul_zero, zero_mul]
  field_simp
end aux_sym_6097

end aux_sym_2832.aux_sym_7288.aux_sym_2880
