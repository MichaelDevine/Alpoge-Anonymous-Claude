import Proofs.NumberField.NumberFieldMvpolyMatrixExists2
import Proofs.Matrix.MatrixLinearMapRingHom17
import Proofs.NumberField.NumberFieldMatrixLinearMapEq9
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly87

section

section
open aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
open Matrix Module
noncomputable section
namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {K M L : intermediateFieldDef_80} [NumberField K] [NumberField M] [NumberField L] {A : AuxNs4790 K}
    {e : auxDef_6726 →+* ℂ}
  {ε : ℚ → auxDef_6726} {g l : ℕ} {X : MatrixRingHomComplexStruct2 M e ε (Fin g)}
    {π : auxDef_12653 (Fin g) →+ auxDef_4766 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → auxDef_12653 n →ₗ[ℚ] auxDef_12653 (Fin g)}

structure AuxNs6550 (X : MatrixRingHomComplexStruct2 M e ε (Fin g))
    (π : auxDef_12653 (Fin g) →+ auxDef_4766 A) (W : Matrix n n ℂ)
    (φ : ι → auxDef_12653 n →ₗ[ℚ] auxDef_12653 (Fin g)) (l : ℕ) : Prop where
  aux_sym_8675 : AuxNs872 A X π
  sg : AuxNs628 W
  iso : AuxNs2145 W X.Ω φ l
  aux_sym_1139 : ∀ x : ι → auxDef_12653 (Fin g), ∃ a, ∀ i, φ i a = x i
  low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ auxDef_6338 n
  up : ∀ a ∈ auxDef_6338 n, ∀ i, π (l • φ i a) = 0

def linearMapDef_119 (ε : ℚ → auxDef_6726) (π : auxDef_12653 (Fin g) →+ auxDef_4766 A) (φ : ι →
    auxDef_12653 n →ₗ[ℚ] auxDef_12653 (Fin g)) (γ : auxDef_8156 K) :
    Prop :=
  auxDef_1408 A ε γ ∧ ∃ c : ℕ, c ≠ 0 ∧
    ∀ (N : ℕ) (U : auxDef_12653 (Fin g) →ₗ[ℚ] auxDef_12653 (Fin g)), c ∣ N →
    (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (auxDef_2073 a b)) = ε (auxDef_2073 (U a) (U b))) →
    ∃ U' : auxDef_12653 n →ₗ[ℚ] auxDef_12653 n, (∀ i a, φ i (U' a) = U (φ i a)) ∧
      ∀ a, 8 • a ∈ auxDef_6338 n → U' a - a ∈ auxDef_6338 n

def ringHomPrimeDef_8 {C : Type} [AddCommGroup C] (w : auxDef_8156 K → C → C) (m : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (i : auxDef_6726 →+* PadicAlgCl p) (γ : auxDef_8156 K), m < p →
    ringHomPrimeNormDef_2 i 1 γ.1 →
    ∀ (N : ℕ) y, ¬ p ∣ N → N • y = 0 → w γ y = y

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end

section
open aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
open Matrix Module
noncomputable section
namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {K M : intermediateFieldDef_80} {A B C : AuxNs4790 K} {e : auxDef_6726 →+* ℂ} {ε : ℚ →
    auxDef_6726} {g : ℕ} {π : auxDef_12653 (Fin g) →+ auxDef_4766 A}
variable {l : ℕ}

theorem prod_eq_of_matrix_linear_map_lem {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] [Fintype ι]
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ} {φ : ι → auxDef_12653 n →ₗ[ℚ] auxDef_12653 n'} {N : ℕ}
      (h : AuxNs2145 Ω Ω' φ N)
    (h_step_54887 : AuxNs628 Ω) (h_step_27742 : AuxNs628 Ω') :
      ∃ T : ι → auxDef_5114 n → auxDef_5114 n', (∀ i a, T i (aux_sym_10426 a) = aux_sym_10426 (φ i a)) ∧
      ∀ F, AuxNs4011 Ω' 1 F → AuxNs4011 Ω 1 (fun a => ∏ i, F (T i a)) ∧ ∀ w,
        (∀ i, aux_decl_655 1 (aux_sym_10426 (φ i w)) F = F) →
        aux_decl_655 1 (aux_sym_10426 w) (fun a => ∏ i, F (T i a)) = fun a => ∏ i, F (T i a) := by
  choose T hT using fun i => eq_of_linear_map_lem_28 (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, auxDef_850 (T i x) (T i y) = auxDef_850 x y :=
    fun x y => aux_lem_33020.induction_on₂
    (p := fun x y => ∑ i, auxDef_850 (T i x) (T i y) = auxDef_850 x y)
    (isClosed_eq (by unfold auxDef_850; fun_prop) (by
      unfold auxDef_850; fun_prop)) (fun a b => by
      simp only [hT, aux_eq_lem_5770]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨AuxNs4011.aux_decl_100 h_step_54887 (l := fun _ => 1) (fun _ =>
    h_step_27742)
    (fun _ => hu) (fun i => (T i).toLinearMap) A (fun i x => aux_lem_33020.induction_on
      (p := fun x => matrixComplexDef_131 Ω' (T i x) = A i *ᵥ matrixComplexDef_131 Ω x) x
      (isClosed_eq (by unfold matrixComplexDef_131 complexDef_592; fun_prop) (by
        unfold matrixComplexDef_131 complexDef_592; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun w hw => funext fun x => ?_⟩⟩
  rw [aux_decl_655, ← s, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, complexExpDef_7 (∑ i, f i) = ∏ i, complexExpDef_7 (f i) from fun f => by
      rw [complexExpDef_7, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT]
  exact congrFun (hw i) _

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end

section
open aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
open Matrix Module
noncomputable section
namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {K M L : intermediateFieldDef_80} [NumberField K] [NumberField M] [NumberField L] {A : AuxNs4790 K}
    {e : auxDef_6726 →+* ℂ}
  {ε : ℚ → auxDef_6726} {g l : ℕ} {X : MatrixRingHomComplexStruct2 M e ε (Fin g)}
    {π : auxDef_12653 (Fin g) →+ auxDef_4766 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → auxDef_12653 n →ₗ[ℚ] auxDef_12653 (Fin g)}

theorem AuxNs6550.aux_ne_zero_lem_549 (z : AuxNs6550 X π W φ l) :
    ∃ c θ, MatrixRingHomComplexStruct e W c ε θ ∧ ∀ γ : auxDef_8156 K, linearMapDef_119 ε π φ γ → ∀ N : ℕ, N ≠ 0 →
      ∃ U, linearMapDef_105 ε θ γ.1 N U ∧
      ∀ a, N • a ∈ auxDef_6338 _ → ∀ i, γ • π (φ i a) = π (φ i (U a)) := by
  classical
  have h := z.aux_sym_8675
  have s := z.sg
  have iso := z.iso
  obtain ⟨d₀, G, y2⟩ :
    ∃ (d : ℂ) (G : auxDef_12653 n → auxDef_6726), ∀ a, matrixComplexDef_110 W (aux_sym_10426 a) = d * e (G a) :=
    let ⟨_, _, d, _, _, k⟩ := iso.complex_sum_eq_lem_60 s X.aux_sym_5355
    ⟨d, _, k⟩
  obtain ⟨β, hβ⟩ := aux_ne_zero_lem_279 ⟨s, X.aux_sym_5355.ex, y2⟩ 0
  have aux_sym_8407 := aux_mem_lem_1873 two_ne_zero β
  generalize auxDef_8180 β = b at aux_sym_8407 hβ
  have aux_sym_6713 : G b ≠ 0 := fun z => hβ (by simp [auxDef_11566, z])
  obtain ⟨c, θ, aux_sym_5355, h_step_28617⟩ : ∃ c θ, MatrixRingHomComplexStruct e W c ε θ ∧ θ b = 1 :=
    ⟨d₀ * e (G b), fun a => G a / G b,
    ⟨s, X.aux_sym_5355.ex, fun a => by rw [y2, mul_assoc, ← map_mul, mul_div_cancel₀ _ aux_sym_6713]⟩, div_self aux_sym_6713⟩
  have c0 := left_ne_zero_of_mul (aux_ne_zero_lem_279 aux_sym_5355 0).choose_spec
  have t' : AuxNs2352 2 ε θ := AuxNs2352.aux_lem_51 e.injective (RingHom.id _) c0 (by
    convert aux_lem_9821 s two_ne_zero using 2
    exacts [aux_sym_5355.ex _, (aux_sym_5355.aux_sym_5344 _).symm])
  obtain ⟨R, r₁, r₂⟩ := prod_eq_of_matrix_linear_map_lem iso s X.aux_sym_5355.sg
  refine ⟨c, θ, aux_sym_5355, fun γ ⟨f, k, aux_sym_5270, hk⟩ N aux_sym_3759 => ?_⟩
  have : Countable auxDef_6726 := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ auxDef_6726 := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ auxDef_6726).trans (by simp))
  obtain ⟨σ, hσ⟩ := ring_hom_complex_eq_lem_10 e (e.comp (γ.1 : auxDef_6726 →+* auxDef_6726))
  replace hσ : ∀ x, σ (e x) = e (γ.1 x) := hσ
  obtain ⟨F, f₁, f₂, f₃⟩ := h.of_number_field_lem_24 f
  have aux_sym_7933 := iso.ne
  obtain ⟨J, aux_sym_5952⟩ : ∃ J, J = 16 * l * N := ⟨_, rfl⟩
  obtain ⟨U, d, hU⟩ := f₃ (k * (l * J)) (by rw [aux_sym_5952]; positivity)
  obtain ⟨U', pu, fx⟩ := hk _ U (dvd_mul_right _ _) fun a m => ⟨(hU a m).1, (hU a m).2.2⟩
  have lv : ∀ a, J • a ∈ auxDef_6338 _ → ∀ i, π ((k * (l * J)) • φ i a) = 0 := fun a m i => by
    rw [mul_smul, map_nsmul, mul_smul, ← map_nsmul (φ i),
      show π (l • φ i _) = 0 from z.up _ m i, smul_zero]
  have ul : ∀ a ∈ auxDef_6338 _, U' a ∈ auxDef_6338 _ :=
    fun a m => by simpa using add_mem (fx a (nsmul_mem m 8)) m
  have aux_sym_4847 := sum_prod_eq_of_finset_lem_19 t' (Finset.univ : Finset ι)
  have sg : ∀ a, J • a ∈ auxDef_6338 _ → ∀ a', J • a' ∈ auxDef_6338 _ →
    γ.1 (ε (auxDef_2073 a a')) = ε (auxDef_2073 (U' a) (U' a')) :=
    fun a m a' m' => by
      rw [← iso.sum, ← iso.sum (U' a), aux_sym_4847, aux_sym_4847, map_prod]
      exact Finset.prod_congr rfl fun i _ => by
        rw [pu, pu, (hU _ (lv a m i)).2.2 _ (lv a' m' i)]
  obtain ⟨V', hV⟩ := eq_of_linear_map_lem_28 U'
  have m0 : 16 * l ≠ 0 := by positivity
  have := NeZero.mk m0
  have aux_sym_1168 : ∀ x, ∃ a ∈ auxDef_6338 n, aux_sym_10426 a = aux_sym_1429 x := fun x =>
    (aux_eq_lem_14696 (aux_lem_18651 x)).imp fun a k =>
      ⟨aux_iff_lem_353.2 ⟨x, k⟩, k⟩
  have aux_sym_10016 : 16 * l ∣ J := aux_sym_5952 ▸ dvd_mul_right _ _
  obtain ⟨d', hd⟩ := complex_eq_of_matrix_linear_map_lem (σ := σ) (m := 16 * l) s s ⟨8 * l, by
    ring⟩ (r₂ _ X.aux_sym_5355.sg.aux_lem_17611).1
    (r₂ F f₁).1 (by
      obtain ⟨β, k⟩ := aux_ne_zero_lem_279 X.aux_sym_5355 0
      obtain ⟨a, ha⟩ := z.aux_sym_1139 fun _ => auxDef_8180 β
      refine Function.ne_iff.2 ⟨aux_sym_10426 a, Finset.prod_ne_zero_iff.2 fun i _ => ?_⟩
      rw [r₁, ha, X.aux_sym_5355.aux_sym_5344]
      intro o
      refine k ?_
      rw [auxDef_11566, map_mul, mul_left_comm, zero_add, o, mul_zero])
    (fun x => by
      obtain ⟨a, m, q⟩ := aux_sym_1168 x
      rw [← q, ← aux_eq_lem_5706]
      refine (r₂ _ X.aux_sym_5355.sg.aux_lem_17611).2 _ fun i => ?_
      obtain ⟨y, p⟩ := aux_iff_lem_353.1 (nsmul_mem (iso.den i a m) 8)
      rw [map_nsmul, show 16 * l = 2 * (8 * l) by
        ring, mul_smul, aux_eq_lem_5706, mul_smul, p]
      exact aux_eq_lem_16592 X.aux_sym_5355.sg y)
    (fun x => by
      obtain ⟨a, m, q⟩ := aux_sym_1168 x
      rw [← q, ← aux_eq_lem_5706]
      refine (r₂ F f₁).2 _ fun i => ?_
      rw [map_nsmul, mul_smul]
      exact f₂ _ (z.up a m i))
    V'.toLinearMap (((auxDef_6338 _).comap (nsmulAddMonoidHom J)).map
      linearMapDef_27.toAddMonoidHom)
    (c := ∏ _i : ι, σ X.c * d)
    (fun x => by
      obtain ⟨a, m, q⟩ := aux_sym_1168 x
      obtain ⟨a, rfl⟩ := aux_eq_lem_14413 two_ne_zero a
      obtain ⟨y, p⟩ :=
        aux_iff_lem_353.1 (fx a (aux_mem_lem_1008 (by
          decide) m))
      refine ⟨y, ?_⟩
      rw [aux_eq_lem_5877, aux_eq_lem_14980, ← p, ← q, Int.cast_ofNat,
        ← Nat.cast_ofNat (R := ℝ), ← aux_eq_lem_5706,
        ← aux_eq_lem_2824, smul_sub, add_sub_cancel, ← map_nsmul]
      exact hV _)
    (fun x x' p => by
      obtain ⟨a, m, q⟩ := aux_sym_1168 x
      obtain ⟨a', m', q'⟩ := aux_sym_1168 x'
      obtain ⟨a, rfl⟩ := aux_eq_lem_14413 m0 a
      rw [← q, ← q', ← aux_eq_lem_5706] at p
      obtain rfl : U' a = a' := nsmul_right_injective m0
        ((map_nsmul U' _ _).symm.trans (aux_injective_lem_33 ((hV _).symm.trans p)))
      obtain ⟨y, o⟩ :=
        aux_iff_lem_353.1 (aux_mem_lem_724
        (a := a) fun w n => by
        obtain ⟨j, hj⟩ := aux_eq_lem_10841 m' (ul w n)
        have u := congrArg (fun t => t * t) (sg a (aux_mem_lem_1008 aux_sym_10016 m) w
          (nsmul_mem n _))
        beta_reduce at u
        rw [← map_mul, ← t'.add, ← t'.add, hj, ← two_mul (j : ℚ), aux_eq_lem_8613 t',
          map_eq_one_iff _
          γ.1.injective] at u
        obtain ⟨i, hi⟩ := eq_of_complex_lem_823 (r := (auxDef_2073 a w : ℚ)) (by
          rw [← map_one e, ← u, aux_sym_5355.ex]
          push_cast
          rw [two_mul])
        exact ⟨i, by exact_mod_cast hi⟩)
      exact ⟨y, by rw [← q, aux_eq_lem_5706, o]⟩)
    (by
      rintro _ ⟨a, m, rfl⟩
      change σ (∏ i, matrixComplexDef_110 X.Ω (R i (aux_sym_10426 a))) = _ * ∏ i, F (R i (V' (aux_sym_10426 a)))
      rw [hV, map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [r₁, r₁, X.aux_sym_5355.aux_sym_5344, map_mul, hσ, (hU _ (lv a m i)).2.1, pu, mul_assoc])
    (by
      rintro _ ⟨a, m, rfl⟩ _ ⟨a', m', rfl⟩
      change σ (complexExpDef_7 (auxDef_850 (aux_sym_10426 a) (aux_sym_10426 a'))) = complexExpDef_7
        (auxDef_850 (V' (aux_sym_10426 a)) (V' (aux_sym_10426 a')))
      rw [hV, hV, aux_eq_lem_5770, aux_eq_lem_5770, Complex.ofReal_ratCast,
        Complex.ofReal_ratCast, ← aux_sym_5355.ex, ← aux_sym_5355.ex,
        hσ, sg a m a' m'])
    (fun x => (aux_sym_1168 x).imp fun a k => ⟨nsmul_mem k.1 J, k.2⟩)
    fun β => ⟨auxDef_8180 β,
      aux_mem_lem_1008 aux_sym_10016 (aux_mem_lem_1873 m0 β),
      aux_eq_lem_14394 β⟩
  have key : ∀ a, J • a ∈ auxDef_6338 _ → σ c * e (γ.1 (θ a)) = d' * c * e (θ (U' a)) :=
    fun a m => by
    have : σ (matrixComplexDef_110 W (aux_sym_10426 a)) = d' * matrixComplexDef_110 W (V' (aux_sym_10426 a)) :=
      hd _ ⟨a, m, rfl⟩
    rwa [hV, aux_sym_5355.aux_sym_5344, aux_sym_5355.aux_sym_5344, map_mul, hσ, ← mul_assoc] at this
  have aux_sym_5270 := key b (aux_mem_lem_1008 (Dvd.dvd.trans ⟨8 * l, by ring⟩ aux_sym_10016) aux_sym_8407)
  obtain ⟨w, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := eq_of_linear_map_lem_13 t' two_ne_zero fx aux_sym_8407
  rw [aux_sym_2416, t'.aux_sym_5201 b w aux_sym_3055, aux_sym_9490, h_step_28617, one_mul, map_one, map_one, mul_one, mul_one] at aux_sym_5270
  have up : ∀ {a : auxDef_12653 n}, N • a ∈ auxDef_6338 _ → J • a ∈ auxDef_6338 _ :=
    aux_mem_lem_1008 (aux_sym_5952 ▸ dvd_mul_left _ _)
  refine ⟨U', ⟨ul, fun a m => ⟨e.injective (mul_left_cancel₀ ((_root_.map_ne_zero σ).2 c0) ?_),
    fun a' m' => sg a (up m) a' (up m')⟩⟩, fun a m i => (hU _ (lv a (up m) i)).1.trans
      (congrArg π (pu i a).symm)⟩
  rw [key a (up m), aux_sym_5270]

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end

section
open aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
open Matrix Module
noncomputable section
namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {K M L : intermediateFieldDef_80} [NumberField K] [NumberField M] [NumberField L] {A : AuxNs4790 K}
    {e : auxDef_6726 →+* ℂ}
  {ε : ℚ → auxDef_6726} {g l : ℕ} {X : MatrixRingHomComplexStruct2 M e ε (Fin g)}
    {π : auxDef_12653 (Fin g) →+ auxDef_4766 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → auxDef_12653 n →ₗ[ℚ] auxDef_12653 (Fin g)}
omit [NumberField K] [NumberField M]

theorem AuxNs872.aux_lem_18994 (h : AuxNs872 A X π) (aux_sym_7933 : l ≠ 0)
    (k : ∀ a ∈ auxDef_6338 _, π (l • a) = 0) :
    AuxNs6550 X π X.Ω (fun _ : Unit => .id) l :=
  ⟨h, X.aux_sym_5355.sg, ⟨fun _ => linear_map_lem_15, by simp, aux_sym_7933, fun _ _ q => nsmul_mem q _⟩,
    fun x => ⟨x (), fun _ => rfl⟩, fun _ q => h.ker.1 (q ()), fun a q _ => k a q⟩

theorem AuxNs872.aux_lem_16211 (h : AuxNs872 A X π) (aux_sym_7933 : l ≠ 0)
    (k : ∀ a ∈ auxDef_6338 _, π (l • a) = 0) {γ : auxDef_8156 K}
    (r : γ.1 (ε (1 / 8)) = ε (1 / 8)) (f : ∀ P : auxDef_4766 A, (8 * l) • P = 0 → γ • P = P) :
    linearMapDef_119 ε π (fun _ : Unit => .id) γ := by
  refine ⟨⟨fun P q => f P (by rw [mul_comm, mul_smul, q, smul_zero]), r⟩, 8 * l, by positivity,
    fun N U ⟨d, hd⟩ u => ⟨U, fun _ _ => rfl, fun a q => h.ker.1 ?_⟩⟩
  have : (8 * l) • π a = 0 := by rw [← map_nsmul, mul_comm, mul_smul, k _ q]
  rw [AddMonoidHom.mem_ker, map_sub, ← (u a (by
    rw [map_nsmul, hd, mul_comm, mul_smul, this, smul_zero])).1, f _ this, sub_self]

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end

section
open aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
open Matrix Module
noncomputable section
namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {K M : intermediateFieldDef_80} {A : AuxNs4790 K} {e : auxDef_6726 →+* ℂ} {ε : ℚ →
    auxDef_6726} {g : ℕ} {X : MatrixRingHomComplexStruct2 M e ε (Fin g)}
  {π : auxDef_12653 (Fin g) →+ auxDef_4766 A} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n']

theorem aux_mem_lem_2536 {L : AddSubgroup (auxDef_12653 n)} (h : L ≤ auxDef_6338 n) {m : ℕ}
    (m0 : m ≠ 0)
    (k : ∀ a ∈ auxDef_6338 n, m • a ∈ L) : ∃ T l, AuxNs582 L T l ∧
      ∃ i, ∀ a, T.symm (linearMapDef_60 (m := fun _ : Fin 8 => n) i a) ∈ auxDef_6338 _ → a ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := matrix_eq_lem_253 m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : auxDef_12653 (auxDef_8038 n) →ₗ[ℚ] Fin 4 → auxDef_12653 n :=
    LinearMap.pi fun i => linearMapDef_21 (σ (.inl i))
  let q : auxDef_12653 (auxDef_8038 n) →ₗ[ℚ] Fin 4 → auxDef_12653 n :=
    LinearMap.pi fun i => linearMapDef_21 (σ (.inr i))
  have all : ∀ {P : auxDef_12653 n → Prop} {a : auxDef_12653 (auxDef_8038 n)}, (∀ i, P (p a i)) →
    (∀ i, P (q a i)) →
      ∀ i, P (linearMapDef_21 i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have aux_sym_6786 : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨auxDef_7158 fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, auxDef_2073 a b = linearMapSumDef_4 (p a) (p b) + linearMapSumDef_4 (q a) (q b) :=
    fun a b => by
    rw [sum_eq_lem_471, ← σ.sum_comp, Fintype.sum_sum_type, sum_eq_lem_903,
      sum_eq_lem_903]
    rfl
  let r := q - matrixLinearMapSumDef A ∘ₗ p
  let L' : AddSubgroup (auxDef_12653 (auxDef_8038 n)) :=
    { carrier := {a | (∀ i, p a i ∈ auxDef_7210 L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ auxDef_7210 L :=
    fun a p b q => aux_eq_lem_8726 (h p) (h q)
  have low : ∀ a, (∀ i, linearMapDef_21 i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (mem_of_matrix_lem_48 A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • linearMapDef_21 i a ∈ auxDef_6338 n := fun a x =>
    all (P := fun y => m • y ∈ auxDef_6338 n) (fun i =>
      aux_mem_lem_2708 k (x.1 i)) fun i =>
        aux_mem_lem_2708 k (by
      have := add_mem (le (x.2 i)) (mem_of_matrix_lem_48 A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : AuxNs1178 (M := ⊥) 1 m L' :=
    ⟨m0, fun a => (iff_of_matrix_lem_46 h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := aux_sym_6786 u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => aux_iff_lem_824.2 fun i => map_nsmul (linearMapDef_21 i) m a ▸ up a x i,
      fun g a a' x y => by
      have := aux_iff_lem_824.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i =>
        map_nsmul (linearMapDef_21 i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : intermediateFieldDef_80) :=
    { to_finiteDimensional :=
      (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ auxDef_6726)) }
  obtain ⟨T, t₁, t₂⟩ := st.linear_map_iff_lem_6
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (linearMapDef_21 i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    σ (.inr 0), fun a x => ?_⟩
  swap
  · have := ((t₂ _).2 x).2 0
    rw [T.apply_symm_apply] at this
    change linearMapDef_21 (n := fun _ : Fin 8 => n) _ _ - matrixLinearMapSumDef A (p _) 0 ∈ L at this
    rwa [show p _ = 0 from funext fun i => (aux_eq_lem_703 _ _ _).trans
      (Pi.single_eq_of_ne (σ.injective.ne Sum.inl_ne_inr) _), map_zero, aux_eq_lem_703,
        Pi.single_eq_same,
      Pi.zero_apply, sub_zero] at this
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - matrixLinearMapSumDef A _ i = y (_ - matrixLinearMapSumDef A _ i)
  rw [map_sub, sum_eq_of_matrix_lem_43, sum_eq_of_matrix_lem_43, map_sum]
  simp only [map_zsmul]
  rfl

theorem of_matrix_complex_lem_27 (q : n ≃ n') (W : Matrix n' n' ℂ) :
    matrixComplexDef_184 W (W.submatrix q q) (linearMapDef_72 q) :=
  ⟨(1 : Matrix n' n' ℂ).submatrix q (Equiv.refl _), fun a =>
    (eq_of_matrix_complex_lem_177 q W (aux_sym_10426 a)).trans (by
    rw [submatrix_mulVec_equiv, one_mulVec]; rfl)⟩

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace aux_sym_4781.AuxNs5712

open Matrix Module IntermediateField

variable {K M L : intermediateFieldDef_80} [NumberField K] [NumberField M] [NumberField L]

theorem number_field_finrank_iff_of_finset_lem {C : Type} [AddCommGroup C] (w : auxDef_8156 K →* AddMonoid.End C)
    {N c : ℕ}
    (hf : {y : C | N • y = 0}.Finite) (hc : {y : C | N • y = 0}.ncard ≤ c)
    (ho : ∃ S : Finset auxDef_6726, ∀ γ : auxDef_8156 K, (∀ z ∈ S, γ.1 z = z) → ∀ y, N • y = 0 →
      w γ y = y) :
    ∃ (L : intermediateFieldDef_80) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ c.factorial * finrank ℚ K ∧
      ∀ γ : auxDef_8156 K, (∀ z ∈ L, γ.1 z = z) ↔ ∀ y, N • y = 0 → w γ y = y := by
  have : IsAlgClosure ℚ auxDef_6726 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ auxDef_6726 := IsAlgClosure.isGalois ℚ auxDef_6726
  obtain ⟨G, -, h2, h3, h4⟩ := AuxNs4048.subgroup_iff_lem w hf hc
  have h1 : subgroupFinsetDef_11 G := ho.imp fun S k γ q => (h4 γ).2 (k γ q)
  have h5 : finrank ℚ (fixedField (G.map (algHomDef_16 K))) = G.index * finrank ℚ K := by
    rw [finrank_eq_fixingSubgroup_index, galois_eq_of_number_field_subgroup_lem h1,
      Subgroup.index_map_of_injective _ (aux_injective_lem_283 K),
        galois_eq_lem, ← finrank_eq_fixingSubgroup_index]
  refine ⟨fixedField (G.map (algHomDef_16 K)),
    @NumberField.mk _ _ inferInstance (.of_finrank_pos
    (h5 ▸ Nat.mul_pos h2.bot_lt finrank_pos)), fun z hz => (mem_fixedField_iff _ _).2 ?_,
    h5 ▸ Nat.mul_le_mul_right _ h3, fun γ => Iff.trans ?_ (h4 γ)⟩
  · rintro _ ⟨g, -, rfl⟩
    exact g.2 z hz
  refine (IntermediateField.mem_fixingSubgroup_iff _ (algHomDef_16 K γ)).symm.trans ?_
  rw [galois_eq_of_number_field_subgroup_lem h1,
    Subgroup.mem_map_iff_mem (aux_injective_lem_283 K)]

theorem number_field_finrank_le_lem_18 {ζ : auxDef_6726} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1) :
    ∃ (L : intermediateFieldDef_80) (_ : NumberField L), K ≤ L ∧ ζ ∈ L ∧ finrank ℚ L ≤ finrank ℚ K * N ∧
      ∀ γ : auxDef_8156 K, γ.1 ζ = ζ → ∀ z ∈ L, γ.1 z = z := by
  have hi : IsIntegral ℚ ζ := .of_pow hN.bot_lt (hζ ▸ isIntegral_one)
  have := adjoin.finiteDimensional hi
  refine ⟨K ⊔ ℚ⟮ζ⟯, {}, le_sup_left, (le_sup_right : ℚ⟮ζ⟯ ≤ _) (mem_adjoin_simple_self ℚ ζ),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ?_), fun γ h z hz => ?_⟩
  · rw [adjoin.finrank hi]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ ζ (Polynomial.monic_X_pow_sub_C 1 hN)
      (by simp [hζ]))).trans Polynomial.natDegree_X_pow_sub_C.le
  have : K ⊔ ℚ⟮ζ⟯ ≤ ((γ.1 : auxDef_6726 →+* auxDef_6726).eqLocusField
    (RingHom.id auxDef_6726)).toIntermediateField
      fun q => SubfieldClass.ratCast_mem _ q := sup_le γ.2 (adjoin_simple_le_iff.2 h)
  exact this hz

variable {A : AuxNs4790 K} {e : auxDef_6726 →+* ℂ} {ε : ℚ →
    auxDef_6726} {g l : ℕ} {X : MatrixRingHomComplexStruct2 M e ε (Fin g)}
  {π : auxDef_12653 (Fin g) →+ auxDef_4766 A} {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι]
    {W : Matrix n n ℂ}
  {φ : ι → auxDef_12653 n →ₗ[ℚ] auxDef_12653 (Fin g)}

theorem prime_eq_zero_lem_2 (z : AuxNs4048.AuxNs6550 X π W φ l) (le : K ≤ L)
    (f : ∀ γ : auxDef_8156 L, AuxNs4048.linearMapDef_119 ε π φ (AuxNs92.aux_decl_105 le γ)) :
    ∃ Y : MatrixRingHomComplexStruct2 L e ε n, Y.Ω = W ∧ ∀ (γ : auxDef_8156 L) (p : ℕ), p.Prime →
      (∀ (N : ℕ) (P : auxDef_4766 A), ¬ p ∣ N → N • P = 0 → AuxNs92.aux_decl_105 le γ • P = P) → ∀ N,
        ¬ p ∣ N → auxDef_13098 Y.Φ γ N := by
  classical
  obtain ⟨c, θ, aux_sym_5355, law⟩ := z.aux_ne_zero_lem_549
  let w : auxDef_8156 L →* AddMonoid.End (auxDef_4766 A) :=
    (DistribMulAction.toAddMonoidEnd (auxDef_8156 K) (auxDef_4766 A)).comp (AuxNs92.aux_decl_105 le)
  let ρ : ι → auxDef_12653 n →+ auxDef_4766 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, aux_sym_3759, hN⟩ := aux_ne_zero_lem_182 a
    obtain ⟨U, -, u⟩ := law _ (f γ) N aux_sym_3759
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ auxDef_6338 n := z.low
  have up : ∀ a ∈ auxDef_6338 n, ∀ i, l • ρ i a = 0 :=
    fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := AuxNs4048.aux_eq_lem_9824 w ρ (auxDef_6338 n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, aux_sym_3308⟩ := coprime_exists_lem (r := 2) l z.iso.ne
  have fx : ∀ γ : auxDef_8156 L, (∀ (j : ℕ) (P : auxDef_4766 A), 2 ^ j • P = 0 →
    AuxNs92.aux_decl_105 le γ • P = P) →
      ∀ j, auxDef_13098 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (AuxNs4048.eq_zero_of_coprime_lem_3 (j := j) hd ?_ (by
      rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := aux_sym_3308
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have aux_sym_7835 : LinearMapRingHomComplexStruct ε θ Φ := by
    refine of_complex_lem_744 aux_sym_5355 ⟨fun γ N aux_sym_3759 => ?_, fun N aux_sym_3759 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N aux_sym_3759
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : auxDef_246 n N × ι =>
        finset_eq_lem_153 (ρ x.2 (auxDef_8180 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := aux_mem_lem_1571 aux_sym_3759 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (AuxNs92.aux_decl_105 le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.aux_sym_8675.eq_zero_of_number_field_lem_12.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, aux_sym_7835, aux_sym_5355⟩, rfl, fun γ p pp u N nd y hy => ?_⟩
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : auxDef_12653 n ⧸ auxDef_6338 n) = x • (p ^ s • a : auxDef_12653 n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end aux_sym_4781.AuxNs5712

end
