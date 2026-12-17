module

public import Proofs.Matrix.MatrixNormLog
import Proofs.Finset.FinsetCardSum47
import Proofs.Finset.FinsetCardOptionIff3

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open Fintype (card)
noncomputable section
open W (F)

def Frame.ρ (aux_sym_2504 : Frame) (h i : ℕ) : ℝ := 2 * (2 * (aux_sym_2504.D * h) + 1) ^ i

section
variable {Z T aux_sym_1614 aux_sym_9040 : Type} [Fintype Z] [Fintype T]
structure AuxStruct232 (D i c : ℕ) (n : ℝ) (L : aux_sym_1614 → aux_sym_9040 → Z → T → T → aux_sym_7418) : Prop where
  aux_sym_2 : ∀ xl aux_sym_9032 z aux_sym_4070 tr, AuxNs6840 0 i (L xl aux_sym_9032 z aux_sym_4070 tr)
  norm : ∀ xl aux_sym_9032, ∑ z, ∑ aux_sym_4070, ∑ tr, aux_sym_2804 D (L xl aux_sym_9032 z aux_sym_4070 tr) ≤ 2 ^ c
  left : AuxNs3503 n fun (p : aux_sym_1614 × T) (q : aux_sym_9040 × Z × T) => L p.1 q.1 q.2.1 p.2 q.2.2
  right : AuxNs3503 n fun (p : aux_sym_1614 × Z × T) (q : aux_sym_9040 × T) => L p.1 q.1 p.2.1 p.2.2 q.2
def sumDef_211 (L : aux_sym_1614 → aux_sym_9040 → Z → T → T → aux_sym_7418) (Φ : Z → T → T → aux_sym_7418) (xl : aux_sym_1614) (aux_sym_9032 : aux_sym_9040) : aux_sym_7418 :=
  ∑ z, ∑ aux_sym_4070, ∑ tr, L xl aux_sym_9032 z aux_sym_4070 tr * Φ z aux_sym_4070 tr
end

def aux_sym_7087 {aux_sym_1614 aux_sym_9040 : Type} [Fintype aux_sym_9040] (s h k : ℕ) (r : ℝ) (A B : aux_sym_1614 → aux_sym_9040 → ℚ) : Prop :=
  ∃ aux_sym_9049 : Matrix aux_sym_1614 aux_sym_9040 ℚ, (aux_sym_9049.rank : ℝ) ≤ r ∧ (∀ x y, |aux_sym_9049 x y| ≤ k * 2 ^ (h + 1)) ∧
    ∀ x y, AuxNs1940 (2 * k / 2 ^ s) (A x y) (B x y + aux_sym_9049 x y)

namespace aux_sym_7087
variable {aux_sym_1614 aux_sym_9040 : Type} [Fintype aux_sym_9040] {s h k k' : ℕ} {r r' : ℝ} {A B C : aux_sym_1614 → aux_sym_9040 → ℚ}
lemma mono (H : aux_sym_7087 s h k r A B) (e : r ≤ r') : aux_sym_7087 s h k r' A B := H.imp fun _ a => ⟨a.1.trans e, a.2⟩
lemma aux_lem_27309 (hr : 0 ≤ r) (H : ∀ x y, AuxNs1940 (2 * k / 2 ^ s) (A x y) (B x y)) : aux_sym_7087 s h k r A B :=
  ⟨0, by simpa using hr, fun x y => by simp only [Matrix.zero_apply, abs_zero]; positivity,
    fun x y => by simpa using H x y⟩
lemma aux_lem_439 (hr : 0 ≤ r) (H : ∀ x y, A x y = B x y) : aux_sym_7087 s h k r A B :=
  aux_lem_27309 hr fun x y => H x y ▸ AuxNs1940.aux_sym_169 (by positivity) _
lemma congr {A' B' : aux_sym_1614 → aux_sym_9040 → ℚ} (H : aux_sym_7087 s h k r A B) (e : ∀ x y, A' x y = A x y) (e' : ∀ x y, B' x y = B x y) :
    aux_sym_7087 s h k r A' B' := by
  rwa [show A' = A from funext₂ e, show B' = B from funext₂ e']
lemma trans (H : aux_sym_7087 s h k r A B) (H' : aux_sym_7087 s h k' r' B C) : aux_sym_7087 s h (k + k') (r + r') A C := by
  obtain ⟨M, r1, a1, c1⟩ := H
  obtain ⟨M', r2, a2, c2⟩ := H'
  refine ⟨M' + M, ?_, fun x y => ?_, fun x y => ?_⟩
  · have : ((M' + M).rank : ℝ) ≤ M'.rank + M.rank := by exact_mod_cast le_of_matrix_lem_101 M' M
    linarith
  · have := abs_add_le (M' x y) (M x y)
    rw [Matrix.add_apply, Nat.cast_add, add_mul]
    linarith [a1 x y, a2 x y]
  · rw [Matrix.add_apply, ← add_assoc]
    refine ((c1 x y).trans ((c2 x y).aux_lem_506 _)).mono (le_of_eq ?_)
    push_cast
    ring
end aux_sym_7087

lemma Frame.aux_le_lem_2164 (aux_sym_2504 : Frame) (h i : ℕ) : 0 ≤ aux_sym_2504.ρ h i := by
  unfold Frame.ρ
  positivity
lemma Frame.aux_le_lem_8950 (aux_sym_2504 : Frame) (h : ℕ) {i j : ℕ} (e : i ≤ j) : aux_sym_2504.ρ h i ≤ aux_sym_2504.ρ h j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) e) zero_le_two

section
variable {Z T aux_sym_1614 aux_sym_9040 : Type} [Fintype Z] [Fintype T] {D i i' c c' m : ℕ} {n : ℝ} {L : aux_sym_1614 → aux_sym_9040 → Z → T → T → aux_sym_7418}
  {Φ : Z → T → T → aux_sym_7418}
lemma AuxStruct232.mono (H : AuxStruct232 D i c n L) (e : i ≤ i') (e' : c ≤ c') : AuxStruct232 D i' c' n L :=
  ⟨fun xl aux_sym_9032 z a b => (H.aux_sym_2 xl aux_sym_9032 z a b).mono le_rfl e,
    fun xl aux_sym_9032 => (H.norm xl aux_sym_9032).trans (pow_le_pow_right₀ one_le_two e'), H.left, H.right⟩
lemma AuxStruct232.aux_sym_189 (H : AuxStruct232 D i c n L) : 0 ≤ n := H.left.aux_sym_189
private lemma AuxStruct232.aux_le_lem_2798 (H : AuxStruct232 D i c n L) (aux_sym_2504 : Frame) (h j k : ℕ) :
    0 ≤ k * aux_sym_2504.ρ h j * n * card T / 2 ^ aux_sym_2504.Δ := by
  have := H.aux_sym_189
  have := aux_sym_2504.aux_le_lem_2164 h j
  positivity
lemma AuxStruct232.aux_lem_27266 (H : AuxStruct232 D i c n L) (e : i ≤ i') (he : ∀ z a b, AuxNs6840 0 i' (Φ z a b)) (xl aux_sym_9032) :
    AuxNs6840 0 i' (sumDef_211 L Φ xl aux_sym_9032) :=
  AuxNs6840.aux_sym_39 fun z _ => AuxNs6840.aux_sym_39 fun a _ => AuxNs6840.aux_sym_39 fun b _ => ((H.aux_sym_2 xl aux_sym_9032 z a b).mono le_rfl e).mul (he z a b)
private lemma sum_eq_lem_173 (xl aux_sym_9032) : sumDef_211 L Φ xl aux_sym_9032 = ∑ q : Z × T × T, L xl aux_sym_9032 q.1 q.2.1 q.2.2 * Φ q.1 q.2.1 q.2.2 := by
  simp only [sumDef_211, Fintype.sum_prod_type]
private lemma AuxStruct232.norm' (H : AuxStruct232 D i c n L) (xl aux_sym_9032) : ∑ q : Z × T × T, aux_sym_2804 D (L xl aux_sym_9032 q.1 q.2.1 q.2.2) ≤ 2 ^ c := by
  simpa only [Fintype.sum_prod_type] using H.norm xl aux_sym_9032
lemma AuxStruct232.aux_le_lem_4259 (H : AuxStruct232 D i c n L) (hn : ∀ z a b, aux_sym_2804 D (Φ z a b) ≤ 2 ^ m) (xl aux_sym_9032) :
    aux_sym_2804 D (sumDef_211 L Φ xl aux_sym_9032) ≤ 2 ^ (c + m) := by
  rw [sum_eq_lem_173]
  refine (sum_le_of_finset_lem_74 _ _).trans ?_
  simpa using sum_le_lem_113 (M := fun q (_ : Unit) => Φ q.1 q.2.1 q.2.2) (H.norm' xl aux_sym_9032) fun q => by
    simpa using hn _ _ _
private lemma sum_eq_lem_752 {Y : Type} [Fintype Y] (M G : Z → T → T → Y → aux_sym_7418) (xl aux_sym_9032) :
    sumDef_211 L (fun z a b => ∑ y, M z a b y * G z a b y) xl aux_sym_9032 = ∑ q : (Z × T × T) × Y,
      L xl aux_sym_9032 q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2 * G q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  simp only [sumDef_211, Fintype.sum_prod_type, mul_sum, mul_assoc]
private lemma AuxStruct232.aux_lem_467 {Y : Type} [Fintype Y] (H : AuxStruct232 D i c n L) {M : Z → T → T → Y → aux_sym_7418}
    (hn : ∀ z a b, ∑ y, aux_sym_2804 D (M z a b y) ≤ 2 ^ m) (xl aux_sym_9032) : ∑ q : (Z × T × T) × Y,
      aux_sym_2804 D (L xl aux_sym_9032 q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2) ≤ 2 ^ (c + m) := by
  rw [Fintype.sum_prod_type]
  exact sum_le_lem_113 (L := fun q : Z × T × T => L xl aux_sym_9032 q.1 q.2.1 q.2.2)
    (M := fun q y => M q.1 q.2.1 q.2.2 y) (H.norm' xl aux_sym_9032) fun q => hn q.1 q.2.1 q.2.2
private lemma AuxStruct232.aux_lem_28569 {n' : ℝ} (H : AuxStruct232 D i c n L) (hl : AuxNs3503 n' fun a (q : Z × T) => Φ q.1 a q.2) :
    AuxNs3503 (n * n') (sumDef_211 L Φ) :=
  (H.left.mul (hl.comp Prod.snd Prod.snd)).aux_sym_39.congr fun xl aux_sym_9032 => by
    simp only [sumDef_211, Fintype.sum_prod_type]
    exact sum_comm
private lemma AuxStruct232.aux_lem_26056 {n' : ℝ} (H : AuxStruct232 D i c n L) (hr : AuxNs3503 n' fun (q : Z × T) b => Φ q.1 q.2 b) :
    AuxNs3503 (n * n') (sumDef_211 L Φ) :=
  (H.right.mul (hr.comp Prod.snd Prod.snd)).aux_sym_39.congr fun xl aux_sym_9032 => by simp only [sumDef_211, Fintype.sum_prod_type]
private lemma AuxStruct232.aux_sym_3195 [Fintype aux_sym_1614] [Fintype aux_sym_9040] {H : ℕ → ℕ} {h : ℕ} {n' : ℝ} (hL : AuxStruct232 D i c n L) (hD : 0 < D)
    (hi : 1 ≤ i) (he : ∀ z a b, AuxNs6840 0 i (Φ z a b)) (hn : ∀ z a b, aux_sym_2804 D (Φ z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hw : AuxNs3503 n' (sumDef_211 L Φ)) :
    ((Matrix.of fun x y => aux_sym_4773 H i (sumDef_211 L Φ x y)).rank : ℝ) ≤ (2 * (D * h) + 1) ^ i * n' ∧
      ∀ x y, |aux_sym_4773 H i (sumDef_211 L Φ x y)| ≤ 2 ^ h := by
  have hn' x y : aux_sym_2804 D (sumDef_211 L Φ x y) ≤ 2 ^ h := (hL.aux_le_lem_4259 hn x y).trans (pow_le_pow_right₀ one_le_two hc)
  refine ⟨?_, fun x y => ?_⟩
  · simpa only [Nat.cast_mul, aux_sym_4773] using
      matrix_le_of_coeff_lem (d := D * h) (auxDef_7234 H i) _ hw (hL.aux_lem_27266 le_rfl he) fun x y e => aux_sym_4947 hD (hn' x y)
  · exact_mod_cast (aux_le_lem_9603 (H := H) hi (hL.aux_lem_27266 le_rfl he x y)).trans (hn' x y)
end

section
variable {Z Z' T T' A aux_sym_1614 aux_sym_9040 : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T'] [Fintype A] {D i c m : ℕ}
  {n : ℝ} {L : aux_sym_1614 → aux_sym_9040 → Z' → T' × T → T' × T → aux_sym_7418} {M : Z' → T' → T' → A → aux_sym_7418}
private def auxDef_4277 (L : aux_sym_1614 → aux_sym_9040 → Z' → T' × T → T' × T → aux_sym_7418) (M : Z' → T' → T' → A → aux_sym_7418)
    (r : Z' → T' → T' → A → Z) (xl : aux_sym_1614) (aux_sym_9032 : aux_sym_9040) (z : Z) (a b : T) : aux_sym_7418 :=
  sumDef_157 (fun q : (Z' × T' × T') × A => L xl aux_sym_9032 q.1.1 (q.1.2.1, a) (q.1.2.2, b) * M q.1.1 q.1.2.1 q.1.2.2 q.2)
    (fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) z

private lemma sum_eq_lem_279 (r : Z' → T' → T' → A → Z) (Φ : Z → T → T → aux_sym_7418) (xl aux_sym_9032) :
    sumDef_211 L (fun z a b => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2) xl aux_sym_9032 = sumDef_211 (auxDef_4277 L M r) Φ xl aux_sym_9032 := by
  rw [sum_eq_lem_752, sum_eq_lem_96, sumDef_211]
  refine Eq.symm ((sum_eq_lem_779 _).trans ?_)
  simp only [auxDef_4277, sum_eq_lem_455]

private lemma AuxStruct232.aux_sym_234 (H : AuxStruct232 D i c n L) (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, AuxNs6840 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, aux_sym_2804 D (M z a b y) ≤ 2 ^ m) : AuxStruct232 D i (c + m) (card T' * n) (auxDef_4277 L M r) where
  aux_sym_2 xl aux_sym_9032 z a b := aux_lem_19017 (fun _ => (H.aux_sym_2 _ _ _ _ _).mul (he _ _ _ _)) _ _
  norm xl aux_sym_9032 := by
    have := H.aux_lem_467 (M := fun z a b y => M z a.1 b.1 y) (fun z a b => hn z a.1 b.1) xl aux_sym_9032
    rw [sum_eq_lem_96] at this
    rw [sum_eq_lem_779]
    exact (sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_lem_223 _ _).trans this
  left := (AuxNs3503.aux_sym_10853 fun a' : T' => AuxNs3503.aux_lem_332 (Y' := Z' × T' × A)
      ((H.left.comp (fun p => (p.1, a', p.2)) fun q => (q.1.1, q.2.1, q.2.2.1, q.1.2.2)).aux_lem_129 fun q =>
        M q.2.1 a' q.2.2.1 q.2.2.2 * aux_sym_294 (q.1.2.1 = r q.2.1 a' q.2.2.1 q.2.2.2))).congr fun p q => by
    simp only [auxDef_4277, sumDef_157, Fintype.sum_prod_type, mul_comm (aux_sym_294 _), mul_assoc]
    exact sum_comm
  right := (AuxNs3503.aux_sym_10853 fun b' : T' => AuxNs3503.aux_lem_332 (Y' := Z' × T' × A)
      ((H.right.swap.comp (fun q => (q.1, b', q.2)) fun p => (p.1.1, p.2.1, p.2.2.1, p.1.2.2)).aux_lem_129 fun p =>
        M p.2.1 p.2.2.1 b' p.2.2.2 * aux_sym_294 (p.1.2.1 = r p.2.1 p.2.2.1 b' p.2.2.2))).swap.congr fun p q => by
    simp only [auxDef_4277, sumDef_157, Fintype.sum_prod_type, mul_comm (aux_sym_294 _), mul_assoc]
    exact (sum_eq_lem_779 _).symm
end

def aux_sym_4500 (aux_sym_2504 : Frame) (h i k c : ℕ) {Z T : Type} [Fintype Z] [Fintype T] (Φ Φ' : Z → T → T → aux_sym_7418) : Prop :=
  ∀ (aux_sym_1614 aux_sym_9040 : Type) [Fintype aux_sym_1614] [Fintype aux_sym_9040] (n : ℝ) (L : aux_sym_1614 → aux_sym_9040 → Z → T → T → aux_sym_7418), AuxStruct232 aux_sym_2504.D i c n L →
    aux_sym_7087 aux_sym_2504.s h k (k * aux_sym_2504.ρ h (i + k) * n * card T / 2 ^ aux_sym_2504.Δ)
      (fun xl aux_sym_9032 => aux_sym_4773 aux_sym_2504.H i (sumDef_211 L Φ xl aux_sym_9032)) fun xl aux_sym_9032 => aux_sym_4773 aux_sym_2504.H (i + k) (sumDef_211 L Φ' xl aux_sym_9032)

namespace aux_sym_4500
variable {aux_sym_2504 : Frame} {h i k k' c c' : ℕ} {Z Z' T T' : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T']
  {Φ Φ' h_step_3463 : Z → T → T → aux_sym_7418}
lemma aux_sym_169 (Φ : Z → T → T → aux_sym_7418) : aux_sym_4500 aux_sym_2504 h i 0 c Φ Φ :=
  fun _ _ _ _ _ _ hL => .aux_lem_439 (hL.aux_le_lem_2798 ..) fun _ _ => rfl
lemma mono (H : aux_sym_4500 aux_sym_2504 h i k c Φ Φ') (e : c' ≤ c) : aux_sym_4500 aux_sym_2504 h i k c' Φ Φ' :=
  fun _ _ _ _ n L hL => H _ _ n L (hL.mono le_rfl e)
lemma congr {Ψ h_step_17131} (H : aux_sym_4500 aux_sym_2504 h i k c Φ Φ') (e : ∀ z a b, Ψ z a b = Φ z a b) (e' : ∀ z a b, h_step_17131 z a b = Φ' z a b) :
    aux_sym_4500 aux_sym_2504 h i k c Ψ h_step_17131 := by
  rwa [show Ψ = Φ from funext₃ e, show h_step_17131 = Φ' from funext₃ e']
lemma trans (H : aux_sym_4500 aux_sym_2504 h i k c Φ Φ') (H' : aux_sym_4500 aux_sym_2504 h (i + k) k' c Φ' h_step_3463) : aux_sym_4500 aux_sym_2504 h i (k + k') c Φ h_step_3463 := by
  intro aux_sym_1614 aux_sym_9040 _ _ n L hL
  rw [← add_assoc]
  refine ((H _ _ n L hL).trans (H' _ _ n L (hL.mono (Nat.le_add_right ..) le_rfl))).mono ?_
  have := hL.aux_sym_189
  rw [Nat.cast_add, add_mul, add_mul, add_mul, add_div]
  gcongr
  exact aux_sym_2504.aux_le_lem_8950 h (Nat.le_add_right ..)
lemma aux_decl_60 {h'} (hF : aux_sym_2504.Flat i (i + k) h') (he : ∀ z a b, AuxNs6840 0 i (Φ z a b)) : aux_sym_4500 aux_sym_2504 h i k c Φ Φ :=
  fun _ _ _ _ _ _ hL => .aux_lem_439 (hL.aux_le_lem_2798 ..) fun xl aux_sym_9032 => (aux_eq_lem_5925 hF (hL.aux_lem_27266 le_rfl he xl aux_sym_9032)).symm
lemma aux_sym_1783 {m h'} (hF : aux_sym_2504.Flat i (i + 1) h') (hE : ∀ z a b, AuxNs6329 i (Φ' z a b) (Φ z a b))
    (he : ∀ z a b, AuxNs6840 0 (i + 1) (Φ' z a b)) (hn : ∀ z a b, aux_sym_2804 aux_sym_2504.D (Φ' z a b) ≤ 2 ^ m) (hc : c + m + aux_sym_2504.s ≤ h') :
    aux_sym_4500 aux_sym_2504 h i 1 c Φ Φ' := by
  refine fun _ _ _ _ n L hL => .aux_lem_27309 (hL.aux_le_lem_2798 ..) fun xl aux_sym_9032 => ?_
  have e : aux_sym_4773 aux_sym_2504.H i (sumDef_211 L Φ xl aux_sym_9032) = aux_sym_4773 aux_sym_2504.H i (sumDef_211 L Φ' xl aux_sym_9032) := by
    have := (AuxNs6329.aux_sym_39 (s := univ) fun z _ => AuxNs6329.aux_sym_39 (s := univ) fun a _ => AuxNs6329.aux_sym_39 (s := univ) fun b _ =>
      (AuxNs6329.aux_sym_169 (L xl aux_sym_9032 z a b)).mul (hE z a b)).aux_sym_4773 (H := aux_sym_2504.H) 1
    simpa only [one_mul, sumDef_211] using this.symm
  rw [e]
  refine (trunc (s := aux_sym_2504.s) (hL.aux_lem_27266 i.le_succ he xl aux_sym_9032) (hL.aux_le_lem_4259 hn xl aux_sym_9032) ?_).mono ?_
  · exact hc.trans (hF.aux_sym_6851 le_rfl i.lt_succ_self).2.2
  · gcongr
    norm_num
lemma aux_decl_412 {Y U : Type} [Fintype Y] [Fintype U] {m u σ h' : ℕ} {p : AuxNs841} (hF : aux_sym_2504.Flat i (i + 1) h')
    (L : Z → T → T → Y → aux_sym_7418) (I : Z → T → T → Y → U → Prop) (g : Z → T → T → Y → U → optionDef_97 → aux_sym_7418)
    (hL : ∀ z a b y, AuxNs6840 0 i (L z a b y)) (hn : ∀ z a b, ∑ y, aux_sym_2804 aux_sym_2504.D (L z a b y) ≤ 2 ^ m)
    (hg : ∀ z a b y u, AuxNs2322 aux_sym_2504.D i p (I z a b y u) (g z a b y u)) (hU : card U ≤ u)
    (hc : c + m + u * (p.m + 2) + aux_sym_2504.s ≤ h') (hp : p.AuxNs1035 h' u σ) :
    aux_sym_4500 aux_sym_2504 h i 1 c (fun z a b => ∑ y, L z a b y * ∏ u, aux_sym_294 (I z a b y u))
      fun z a b => ∑ y, L z a b y * ∑ st : U → optionDef_97, aux_sym_294 (auxDef_7743 σ st) * ∏ u, g z a b y u (st u) := by
  refine fun _ _ _ _ n L' hL' => .aux_lem_27309 (hL'.aux_le_lem_2798 ..) fun xl aux_sym_9032 => ?_
  obtain ⟨h1, h2, h3⟩ := hF.aux_sym_6851 le_rfl i.lt_succ_self
  rw [sum_eq_lem_752, sum_eq_lem_752, Nat.cast_one, mul_one]
  exact sum_prod_of_card_lem_5 _ (fun q : (Z × T × T) × Y => I q.1.1 q.1.2.1 q.1.2.2 q.2) (fun q => g q.1.1 q.1.2.1 q.1.2.2 q.2)
    h1 h2 h3 (fun q => (hL'.aux_sym_2 _ _ _ _ _).mul (hL _ _ _ _)) (hL'.aux_lem_467 hn xl aux_sym_9032) (fun q u => hg ..) hU hc hp
lemma drop {m : ℕ} {aux_sym_4818 aux_sym_10287 : Z → T → T → aux_sym_7418} (hF : aux_sym_2504.Flat i (i + 1) h)
    (e : ∀ z a b, Φ z a b = Φ' z a b + aux_sym_4818 z a b + aux_sym_10287 z a b)
    (he : ∀ z a b, AuxNs6840 0 i (Φ' z a b) ∧ AuxNs6840 0 i (aux_sym_4818 z a b) ∧ AuxNs6840 0 i (aux_sym_10287 z a b))
    (hn : ∀ z a b, aux_sym_2804 aux_sym_2504.D (aux_sym_4818 z a b) ≤ 2 ^ m ∧ aux_sym_2804 aux_sym_2504.D (aux_sym_10287 z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hl : AuxNs3503 (card T / 2 ^ aux_sym_2504.Δ) fun a (q : Z × T) => aux_sym_4818 q.1 a q.2)
    (hr : AuxNs3503 (card T / 2 ^ aux_sym_2504.Δ) fun (q : Z × T) b => aux_sym_10287 q.1 q.2 b) : aux_sym_4500 aux_sym_2504 h i 1 c Φ Φ' := by
  intro aux_sym_1614 aux_sym_9040 _ _ n L hL
  obtain ⟨r1, a1⟩ := hL.aux_sym_3195 (H := aux_sym_2504.H) aux_sym_2504.aux_sym_10774 hF.1 (fun z a b => (he z a b).2.1) (fun z a b => (hn z a b).1) hc
    (hL.aux_lem_28569 hl)
  obtain ⟨r2, a2⟩ := hL.aux_sym_3195 (H := aux_sym_2504.H) aux_sym_2504.aux_sym_10774 hF.1 (fun z a b => (he z a b).2.2) (fun z a b => (hn z a b).2) hc
    (hL.aux_lem_26056 hr)
  refine ⟨(.of fun x y => aux_sym_4773 aux_sym_2504.H i (sumDef_211 L aux_sym_4818 x y)) + .of fun x y => aux_sym_4773 aux_sym_2504.H i (sumDef_211 L aux_sym_10287 x y), ?_,
    fun x y => ?_, fun x y => ?_⟩
  · refine (Nat.cast_le.2 (le_of_matrix_lem_101 _ _)).trans ?_
    have := hL.aux_sym_189
    calc _ ≤ aux_sym_2504.ρ h i * n * card T / 2 ^ aux_sym_2504.Δ := by
          rw [Nat.cast_add, Frame.ρ]
          refine (add_le_add r1 r2).trans (le_of_eq ?_)
          ring
      _ ≤ _ := by
          rw [Nat.cast_one, one_mul]
          gcongr
          exact aux_sym_2504.aux_le_lem_8950 h i.le_succ
  · refine (abs_add_le _ _).trans ((add_le_add (a1 x y) (a2 x y)).trans (le_of_eq ?_))
    push_cast
    ring
  · have split : sumDef_211 L Φ x y = sumDef_211 L Φ' x y + (sumDef_211 L aux_sym_4818 x y + sumDef_211 L aux_sym_10287 x y) := by
      simp only [sumDef_211, e, mul_add, sum_add_distrib, add_assoc]
    simp only [Matrix.add_apply, Matrix.of_apply]
    rw [aux_eq_lem_5925 hF (hL.aux_lem_27266 le_rfl (fun z a b => (he z a b).1) x y), split, aux_sym_4773, aux_eq_lem_3702, aux_eq_lem_3702]
    exact AuxNs1940.aux_sym_169 (by positivity) _
lemma aux_sym_234 {A : Type} [Fintype A] {m : ℕ} (H : aux_sym_4500 aux_sym_2504 h i k (c + m) Φ Φ') (M : Z' → T' → T' → A → aux_sym_7418)
    (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, AuxNs6840 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, aux_sym_2804 aux_sym_2504.D (M z a b y) ≤ 2 ^ m) :
    aux_sym_4500 aux_sym_2504 h i k c (fun z (a b : T' × T) => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2)
      fun z a b => ∑ y, M z a.1 b.1 y * Φ' (r z a.1 b.1 y) a.2 b.2 := by
  intro aux_sym_1614 aux_sym_9040 _ _ n L hL
  refine ((H _ _ _ _ (hL.aux_sym_234 r he hn)).congr (fun xl aux_sym_9032 => ?_) fun xl aux_sym_9032 => ?_).mono (le_of_eq ?_)
  · rw [sum_eq_lem_279]
  · rw [sum_eq_lem_279]
  · rw [Fintype.card_prod, Nat.cast_mul]
    ring
lemma aux_lem_512 (H : aux_sym_4500 aux_sym_2504 h i k c Φ Φ') (e : T' ≃ T) :
    aux_sym_4500 aux_sym_2504 h i k c (fun z a b => Φ z (e a) (e b)) fun z a b => Φ' z (e a) (e b) := by
  intro aux_sym_1614 aux_sym_9040 _ _ n L hL
  have hp (Ψ : Z → T → T → aux_sym_7418) xl aux_sym_9032 : sumDef_211 L (fun z a b => Ψ z (e a) (e b)) xl aux_sym_9032 =
      sumDef_211 (fun xl aux_sym_9032 z a b => L xl aux_sym_9032 z (e.symm a) (e.symm b)) Ψ xl aux_sym_9032 := by
    simp only [sumDef_211, ← e.sum_comp, e.symm_apply_apply]
  have hL' : AuxStruct232 aux_sym_2504.D i c n fun xl aux_sym_9032 z a b => L xl aux_sym_9032 z (e.symm a) (e.symm b) :=
    ⟨fun _ _ _ _ _ => hL.aux_sym_2 _ _ _ _ _, fun xl aux_sym_9032 => by
      simpa only [← e.sum_comp, e.symm_apply_apply] using hL.norm xl aux_sym_9032,
    hL.left.comp (fun p : aux_sym_1614 × T => (p.1, e.symm p.2)) fun q : aux_sym_9040 × Z × T => (q.1, q.2.1, e.symm q.2.2),
    hL.right.comp (fun p : aux_sym_1614 × Z × T => (p.1, p.2.1, e.symm p.2.2)) fun q : aux_sym_9040 × T => (q.1, e.symm q.2)⟩
  rw [Fintype.card_congr e]
  exact (H _ _ n _ hL').congr (fun xl aux_sym_9032 => by rw [hp]) fun xl aux_sym_9032 => by rw [hp]
end aux_sym_4500

def aux_sym_215 {Γ aux_sym_4990 O T aux_sym_1614 aux_sym_9040 : Type} [Fintype Γ] [Fintype aux_sym_4990] {B : ℕ} (e : Fin B → (aux_sym_4990 ≃ O × T))
    (Ll : Γ → aux_sym_1614 → aux_sym_4990 → aux_sym_7418) (Lr : Γ → aux_sym_9040 → aux_sym_4990 → aux_sym_7418) (aux_sym_9224 : Fin B → Γ × O × O → T → T → aux_sym_7418) (xl : aux_sym_1614) (aux_sym_9032 : aux_sym_9040) : aux_sym_7418 :=
  ∑ γ, ∑ sg : Fin (B + 1) → aux_sym_4990, Ll γ xl (sg 0) * Lr γ aux_sym_9032 (sg (.last B)) *
    ∏ c, aux_sym_9224 c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg c.succ)).2

section
variable {Γ aux_sym_4990 O T aux_sym_1614 aux_sym_9040 : Type} [Fintype Γ] [Fintype aux_sym_4990] [Fintype O] [Fintype T]
private def aux_decl_164 (e : aux_sym_4990 ≃ O × T) (C : Γ × O × O → T → T → aux_sym_7418) (γ : Γ) (s s' : aux_sym_4990) : aux_sym_7418 :=
  C (γ, (e s).1, (e s').1) (e s).2 (e s').2
private def auxDef_8875 (e : aux_sym_4990 ≃ O × T) (Ll : Γ → aux_sym_1614 → aux_sym_4990 → aux_sym_7418) (R : Γ → aux_sym_9040 → aux_sym_4990 → aux_sym_7418) (xl : aux_sym_1614) (aux_sym_9032 : aux_sym_9040)
    (z : Γ × O × O) (a b : T) : aux_sym_7418 := Ll z.1 xl (e.symm (z.2.1, a)) * R z.1 aux_sym_9032 (e.symm (z.2.2, b))

private lemma sum_eq_lem_602 {K : Type} [AddCommMonoid K] (e : aux_sym_4990 ≃ O × T) (G : Γ → aux_sym_4990 → aux_sym_4990 → K) :
    ∑ z : Γ × O × O, ∑ a, ∑ b, G z.1 (e.symm (z.2.1, a)) (e.symm (z.2.2, b)) = ∑ γ, ∑ s, ∑ s', G γ s s' := by
  simp only [← e.symm.sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun γ _ => sum_congr rfl fun o _ => sum_comm

private lemma sum_eq_lem_534 (e : aux_sym_4990 ≃ O × T) (Ll : Γ → aux_sym_1614 → aux_sym_4990 → aux_sym_7418) (R : Γ → aux_sym_9040 → aux_sym_4990 → aux_sym_7418)
    (C : Γ × O × O → T → T → aux_sym_7418) (xl aux_sym_9032) :
    sumDef_211 (auxDef_8875 e Ll R) C xl aux_sym_9032 = ∑ γ, ∑ s', (∑ s, Ll γ xl s * aux_decl_164 e C γ s s') * R γ aux_sym_9032 s' := by
  simp only [sum_mul]
  rw [sum_congr rfl fun γ _ => sum_comm, ← sum_eq_lem_602 e]
  simp only [sumDef_211, auxDef_8875, aux_decl_164, e.apply_symm_apply, mul_right_comm]

private lemma card_lem_47 {D i g a b : ℕ} (e : aux_sym_4990 ≃ O × T) {Ll : Γ → aux_sym_1614 → aux_sym_4990 → aux_sym_7418} {R : Γ → aux_sym_9040 → aux_sym_4990 → aux_sym_7418}
    (e1 : ∀ γ x s, AuxNs6840 0 i (Ll γ x s)) (e2 : ∀ γ x s, AuxNs6840 0 i (R γ x s)) (n1 : ∀ γ x s, aux_sym_2804 D (Ll γ x s) ≤ 2 ^ a)
    (aux_sym_6544 : ∀ γ x s, aux_sym_2804 D (R γ x s) ≤ 2 ^ b) (hΓ : card Γ ≤ 2 ^ g) (hS : card aux_sym_4990 ≤ 2 ^ g) :
    AuxStruct232 D i (g + g + g + (a + b)) (card (Γ × O)) (auxDef_8875 e Ll R) where
  aux_sym_2 _ _ _ _ _ := (e1 _ _ _).mul (e2 _ _ _)
  norm xl aux_sym_9032 := by
    refine (sum_eq_lem_602 e fun γ s s' => aux_sym_2804 D (Ll γ xl s * R γ aux_sym_9032 s')).le.trans ?_
    simp only [← Fintype.sum_prod_type']
    refine sum_le_of_card_lem_5 ?_ fun q => aux_le_lem_2103 (n1 _ _ _) (aux_sym_6544 _ _ _)
    simp only [Fintype.card_prod, pow_add, ← mul_assoc]
    gcongr
  left := AuxNs3503.index (fun (j : Γ × O) (p : aux_sym_1614 × T) => Ll j.1 p.1 (e.symm (j.2, p.2)))
    (fun q : aux_sym_9040 × (Γ × O × O) × T => R q.2.1.1 q.1 (e.symm (q.2.1.2.2, q.2.2))) fun q => (q.2.1.1, q.2.1.2.1)
  right := (AuxNs3503.index (fun (j : Γ × O) (q : aux_sym_9040 × T) => R j.1 q.1 (e.symm (j.2, q.2)))
    (fun p : aux_sym_1614 × (Γ × O × O) × T => Ll p.2.1.1 p.1 (e.symm (p.2.1.2.1, p.2.2)))
    fun p => (p.2.1.1, p.2.1.2.2)).swap.congr fun _ _ => mul_comm _ _

private lemma card_sum_lem_14 {aux_sym_2504 : Frame} [Fintype aux_sym_1614] [Fintype aux_sym_9040] {B h i k c l m g : ℕ} (e : Fin B → (aux_sym_4990 ≃ O × T))
    (Ll : Γ → aux_sym_1614 → aux_sym_4990 → aux_sym_7418) (Lr : Γ → aux_sym_9040 → aux_sym_4990 → aux_sym_7418) (aux_sym_9224 h_step_11089 : Fin B → Γ × O × O → T → T → aux_sym_7418)
    (H : ∀ j, aux_sym_4500 aux_sym_2504 h (i + j.1 * k) k c (aux_sym_9224 j) (h_step_11089 j))
    (e1 : ∀ γ x s, AuxNs6840 0 i (Ll γ x s)) (e2 : ∀ γ x s, AuxNs6840 0 i (Lr γ x s)) (aux_sym_7858 : ∀ j z a b, AuxNs6840 0 i (aux_sym_9224 j z a b))
    (aux_sym_755 : ∀ j z a b, AuxNs6840 0 (i + (j.1 + 1) * k) (h_step_11089 j z a b))
    (n1 : ∀ γ x s, aux_sym_2804 aux_sym_2504.D (Ll γ x s) ≤ 2 ^ l) (aux_sym_6544 : ∀ γ x s, aux_sym_2804 aux_sym_2504.D (Lr γ x s) ≤ 2 ^ m)
    (aux_sym_1186 : ∀ j z a b, aux_sym_2804 aux_sym_2504.D (aux_sym_9224 j z a b) ≤ 2 ^ m) (aux_sym_9071 : ∀ j z a b, aux_sym_2804 aux_sym_2504.D (h_step_11089 j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card aux_sym_4990 ≤ 2 ^ g) (hc : l + 2 * g + B * (g + m) ≤ c) :
    aux_sym_7087 aux_sym_2504.s h (B * k) (B * k * aux_sym_2504.ρ h (i + B * k) * card Γ * card aux_sym_4990 / 2 ^ aux_sym_2504.Δ)
      (fun xl aux_sym_9032 => aux_sym_4773 aux_sym_2504.H i (∑ γ, ∑ s, Ll γ xl s * sumDef_100 (fun j => aux_decl_164 (e j) (aux_sym_9224 j) γ) (Lr γ aux_sym_9032) s))
      fun xl aux_sym_9032 => aux_sym_4773 aux_sym_2504.H (i + B * k)
        (∑ γ, ∑ s, Ll γ xl s * sumDef_100 (fun j => aux_decl_164 (e j) (h_step_11089 j) γ) (Lr γ aux_sym_9032) s) := by
  induction B generalizing i l Ll with
  | zero => exact .aux_lem_439 (by simp) fun xl aux_sym_9032 => by simp [sumDef_100]
  | succ B ih =>
    have first := H 0 _ _ _ _ ((card_lem_47 (e 0)
      (R := fun γ aux_sym_9032 => sumDef_100 (fun j : Fin B => aux_decl_164 (e j.succ) (aux_sym_9224 j.succ) γ) (Lr γ aux_sym_9032)) e1
      (fun γ x s => aux_lem_32814 (fun _ _ _ => aux_sym_7858 _ _ _ _) (e2 γ x) s) n1
      (fun γ x s => le_of_card_lem_18 hS (fun _ _ _ => aux_sym_1186 _ _ _ _) (aux_sym_6544 γ x) s) hΓ hS).mono (Nat.le_add_right ..)
      (by rw [add_one_mul] at hc; omega))
    have hk : i ≤ i + k := Nat.le_add_right ..
    have aux_sym_5108 := ih (i := i + k) (l := g + (l + m)) (fun j => e j.succ)
      (fun γ xl s' => ∑ s, Ll γ xl s * aux_decl_164 (e 0) (h_step_11089 0) γ s s') (fun j => aux_sym_9224 j.succ) (fun j => h_step_11089 j.succ)
      (fun j => by convert H j.succ using 1; rw [Fin.val_succ]; ring)
      (fun γ x s' => AuxNs6840.aux_sym_39 fun s _ => ((e1 _ _ _).mono le_rfl hk).mul ((aux_sym_755 0 _ _ _).mono le_rfl (by simp)))
      (fun γ x s => (e2 γ x s).mono le_rfl hk) (fun j z a b => (aux_sym_7858 _ z a b).mono le_rfl hk)
      (fun j z a b => (aux_sym_755 j.succ z a b).mono le_rfl (by rw [Fin.val_succ]; exact le_of_eq (by ring)))
      (fun γ x s' => (sum_le_of_finset_lem_74 _ _).trans
        (sum_le_of_card_lem_5 hS fun s => aux_le_lem_2103 (n1 _ _ _) (aux_sym_9071 0 _ _ _)))
      (fun j => aux_sym_1186 j.succ) (fun j => aux_sym_9071 j.succ) (by rw [add_one_mul] at hc; omega)
    simp only [sum_eq_lem_534, Fin.val_zero, zero_mul, add_zero] at first
    simp only [sum_eq_lem_494]
    rw [show (B + 1) * k = k + B * k by ring, ← add_assoc]
    refine (first.trans aux_sym_5108).mono ?_
    rw [Fintype.card_congr (e 0), Fintype.card_prod, Fintype.card_prod]
    have := aux_sym_2504.aux_le_lem_8950 h (Nat.le_add_right (i + k) (B * k))
    calc _ ≤ k * aux_sym_2504.ρ h (i + k + B * k) * (card Γ * card O : ℕ) * card T / 2 ^ aux_sym_2504.Δ + _ := by gcongr
      _ = _ := by
        push_cast
        ring
end

theorem card_lem_115 {aux_sym_2504 : Frame} {Γ aux_sym_4990 O T aux_sym_1614 aux_sym_9040 : Type} [Fintype Γ] [Fintype aux_sym_4990] [Fintype O] [Fintype T] [Fintype aux_sym_1614]
    [Fintype aux_sym_9040] {B h i k c m g : ℕ} (e : Fin B → (aux_sym_4990 ≃ O × T)) (Ll : Γ → aux_sym_1614 → aux_sym_4990 → aux_sym_7418) (Lr : Γ → aux_sym_9040 → aux_sym_4990 → aux_sym_7418)
    (aux_sym_9224 h_step_11089 : Fin B → Γ × O × O → T → T → aux_sym_7418) (H : ∀ j, aux_sym_4500 aux_sym_2504 h (i + j.1 * k) k c (aux_sym_9224 j) (h_step_11089 j))
    (e1 : ∀ γ x s, AuxNs6840 0 i (Ll γ x s)) (e2 : ∀ γ x s, AuxNs6840 0 i (Lr γ x s)) (aux_sym_7858 : ∀ j z a b, AuxNs6840 0 i (aux_sym_9224 j z a b))
    (aux_sym_755 : ∀ j z a b, AuxNs6840 0 (i + (j.1 + 1) * k) (h_step_11089 j z a b))
    (n1 : ∀ γ x s, aux_sym_2804 aux_sym_2504.D (Ll γ x s) ≤ 2 ^ m) (aux_sym_6544 : ∀ γ x s, aux_sym_2804 aux_sym_2504.D (Lr γ x s) ≤ 2 ^ m)
    (aux_sym_1186 : ∀ j z a b, aux_sym_2804 aux_sym_2504.D (aux_sym_9224 j z a b) ≤ 2 ^ m) (aux_sym_9071 : ∀ j z a b, aux_sym_2804 aux_sym_2504.D (h_step_11089 j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card aux_sym_4990 ≤ 2 ^ g) (hc : (B + 2) * (g + m) ≤ c) :
    aux_sym_7087 aux_sym_2504.s h (B * k) (B * k * aux_sym_2504.ρ h (i + B * k) * card Γ * card aux_sym_4990 / 2 ^ aux_sym_2504.Δ)
      (fun xl aux_sym_9032 => aux_sym_4773 aux_sym_2504.H i (aux_sym_215 e Ll Lr aux_sym_9224 xl aux_sym_9032))
      fun xl aux_sym_9032 => aux_sym_4773 aux_sym_2504.H (i + B * k) (aux_sym_215 e Ll Lr h_step_11089 xl aux_sym_9032) := by
  have hl (C : Fin B → Γ × O × O → T → T → aux_sym_7418) xl aux_sym_9032 : aux_sym_215 e Ll Lr C xl aux_sym_9032 =
      ∑ γ, ∑ s, Ll γ xl s * sumDef_100 (fun j => aux_decl_164 (e j) (C j) γ) (Lr γ aux_sym_9032) s :=
    sum_congr rfl fun γ _ => sum_prod_lem_9 (Ll γ xl) (fun j => aux_decl_164 (e j) (C j) γ) (Lr γ aux_sym_9032)
  simp only [hl]
  exact card_sum_lem_14 e Ll Lr aux_sym_9224 h_step_11089 H e1 e2 aux_sym_7858 aux_sym_755 n1 aux_sym_6544 aux_sym_1186 aux_sym_9071 hΓ hS (by rw [add_mul] at hc; omega)

def aux_sym_4293 {R : Type} [Fintype R] (aux_sym_5829 : R → Option (ℕ × Bool)) (κ : R → F) (j : ℕ × Bool) : ℕ :=
  #{r | aux_sym_5829 r = some j ∧ κ r = 1}

structure AuxStruct66 where
  aux_sym_2504 : Frame
  h : ℕ
  i₀ : ℕ
  Q : ℕ
  c : ℕ
  σ : ℕ

def AuxNs62 (p : AuxStruct66) (k : ℕ) {X R : Type} [Fintype X] [Fintype R] (f : X → aux_sym_7418) (aux_sym_5829 : R → Option (ℕ × Bool))
    (V : (R → F) → X → aux_sym_7418) : Prop :=
  (∀ r j, aux_sym_5829 r = some j → p.i₀ ≤ j.1 ∧ j.1 < p.i₀ + k) ∧
  ∀ (Q : Type) [Fintype Q], card Q ≤ p.Q → ∀ L : (Q → X) → aux_sym_7418, (∀ x, AuxNs6840 0 p.i₀ (L x)) →
    ∑ x, aux_sym_2804 p.aux_sym_2504.D (L x) ≤ 2 ^ p.c →
    AuxNs1940 (2 * k / 2 ^ p.aux_sym_2504.s) (aux_sym_4773 p.aux_sym_2504.H p.i₀ (∑ x, L x * ∏ q, f (x q)))
      (aux_sym_4773 p.aux_sym_2504.H (p.i₀ + k) (∑ x, L x * ∑ κ : Q → R → F, aux_sym_294 (∀ j, ∑ q, aux_sym_4293 aux_sym_5829 (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (x q)))

namespace AuxNs62
variable {p : AuxStruct66} {k : ℕ} {X R R' : Type} [Fintype X] [Fintype R] [Fintype R'] {f : X → aux_sym_7418}
  {aux_sym_5829 : R → Option (ℕ × Bool)} {V : (R → F) → X → aux_sym_7418}
lemma aux_sym_169 (f : X → aux_sym_7418) : AuxNs62 p 0 (R := Empty) f nofun fun _ => f := by
  refine ⟨nofun, fun Q _ _ L _ _ => ?_⟩
  have e (x : Q → X) : ∑ κ : Q → Empty → F, aux_sym_294 (∀ j, ∑ q, aux_sym_4293 nofun (κ q) j ≤ p.σ) * ∏ q, f (x q) =
      ∏ q, f (x q) := by
    rw [Fintype.sum_eq_single (fun _ => nofun) fun _ h => absurd (Subsingleton.elim _ _) h, aux_eq_lem_2840 (by simp [aux_sym_4293]),
      one_mul]
  simp only [e]
  exact AuxNs1940.aux_sym_169 (by simp) _
lemma aux_decl_60 (H : AuxNs62 p k f aux_sym_5829 V) (hF : p.aux_sym_2504.Flat p.i₀ (p.i₀ + k + 1) p.h) (he : ∀ κ x, AuxNs6840 0 (p.i₀ + k) (V κ x)) :
    AuxNs62 p (k + 1) f aux_sym_5829 V := by
  refine ⟨fun r j e => ⟨(H.1 r j e).1, (H.1 r j e).2.trans (by omega)⟩, fun Q _ hQ L hL hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF.aux_sym_6851 (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  rw [← add_assoc, aux_eq_lem_9889 h1 (AuxNs6840.aux_sym_39 fun x _ => ((hL x).mono le_rfl (Nat.le_add_right ..)).mul
    (AuxNs6840.aux_sym_39 fun κ _ => (AuxNs5954.aux_sym_294 _).aux_sym_2.mul (AuxNs6840.aux_decl_100 fun q _ => he _ _))) (h2.trans h3)]
  refine (H.2 Q hQ L hL hn).mono ?_
  gcongr
  omega
private lemma eq_of_option_lem_2 {U B : Type} [Fintype U] [Fintype B] (aux_sym_5829 : R → Option (ℕ × Bool)) (n : ℕ)
    (ω : R ⊕ U × (Bool ⊕ B) → F) (j : ℕ × Bool) :
    aux_sym_4293 (Sum.elim aux_sym_5829 fun r => r.2.elim (fun c => some (n, c)) fun _ => none) ω j =
      aux_sym_4293 aux_sym_5829 (fun r => ω (.inl r)) j + if j.1 = n then #{u | ω (.inr (u, .inl j.2)) = 1} else 0 := by
  obtain ⟨a, c⟩ := j
  simp only [aux_sym_4293, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_bool]
  congr 1
  by_cases h : a = n
  · cases c <;> simp [h]
  · simp [h, Ne.symm h]
private lemma sum_iff_lem_17 {Q U B : Type} [Fintype Q] [Fintype U] [Fintype B] {n σ : ℕ}
    (hl : ∀ r j, aux_sym_5829 r = some j → j.1 < n) (ω : Q → R ⊕ U × (Bool ⊕ B) → F) :
    (∀ j, ∑ q, aux_sym_4293 (Sum.elim aux_sym_5829 fun r => r.2.elim (fun c => some (n, c)) fun _ => none) (ω q) j ≤ σ) ↔
      (∀ j, ∑ q, aux_sym_4293 aux_sym_5829 (fun r => ω q (.inl r)) j ≤ σ) ∧
        ∀ c, #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} ≤ σ := by
  have aux_sym_6542 q c : aux_sym_4293 aux_sym_5829 (fun r => ω q (.inl r)) (n, c) = 0 :=
    card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ h => (hl r _ h.1).false)
  have new c : #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} = ∑ q, #{u | ω q (.inr (u, .inl c)) = 1} := by
    simp only [card_filter, Fintype.sum_prod_type]
  simp only [eq_of_option_lem_2, new]
  refine ⟨fun h => ⟨fun j => (sum_le_sum fun q _ => Nat.le_add_right ..).trans (h j), fun c => ?_⟩, fun h j => ?_⟩
  · simpa [aux_sym_6542] using h (n, c)
  · obtain ⟨a, c⟩ := j
    by_cases e : a = n
    · simpa [e, aux_sym_6542] using h.2 c
    · simpa [e] using h.1 (a, c)
theorem aux_sym_302 (H : AuxNs62 p k f aux_sym_5829 V) {A U B : Type} [Fintype A] [Fintype U] [Fintype B] {m u : ℕ} {t : AuxNs841}
    (hF : p.aux_sym_2504.Flat p.i₀ (p.i₀ + k + 1) p.h) (M : (R → F) → X → A → aux_sym_7418) (I : (R → F) → X → A → U → Prop)
    (g : (R → F) → X → A → U → optionDef_97 → aux_sym_7418) (g' : (R → F) → X → A → U → (Bool ⊕ B → F) → aux_sym_7418)
    (hV : ∀ κ x, V κ x = ∑ a, M κ x a * ∏ u, aux_sym_294 (I κ x a u))
    (hM : ∀ κ x a, AuxNs6840 0 (p.i₀ + k) (M κ x a)) (hn : ∀ x, ∑ κ, ∑ a, aux_sym_2804 p.aux_sym_2504.D (M κ x a) ≤ 2 ^ m)
    (hg : ∀ κ x a u, AuxNs2322 p.aux_sym_2504.D (p.i₀ + k) t (I κ x a u) (g κ x a u))
    (hg' : ∀ κ x a u s, g κ x a u s = ∑ b : Bool ⊕ B → F, aux_sym_294 (∀ c, b (.inl c) = aux_sym_294 (s = some c)) * g' κ x a u b)
    (hz : ∀ κ x a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ x a u b = 0)
    (hU : card U ≤ u) (hc : p.c + p.Q * m + p.Q * u * (t.m + 2) + p.aux_sym_2504.s ≤ p.h) (ht : t.AuxNs1035 p.h (p.Q * u) p.σ) :
    AuxNs62 p (k + 1) (R := R ⊕ U × (Bool ⊕ B)) f
      (Sum.elim aux_sym_5829 fun r => r.2.elim (fun c => some (p.i₀ + k, c)) fun _ => none)
      fun ω x => ∑ a, M (fun r => ω (.inl r)) x a * ∏ u, g' (fun r => ω (.inl r)) x a u fun b => ω (.inr (u, b)) := by
  refine ⟨?_, fun Q _ hQ L hL hn' => ?_⟩
  · rintro (r | ⟨u, c | b⟩) j e
    · exact ⟨(H.1 r j e).1, (H.1 r j e).2.trans (by omega)⟩
    · obtain rfl := Option.some.inj e
      exact ⟨Nat.le_add_right .., Nat.lt_succ_self _⟩
    · cases e
  obtain ⟨h1, h2, h3⟩ := hF.aux_sym_6851 (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  let N (x : Q → X) (y : (Q → R → F) × (Q → A)) : aux_sym_7418 :=
    aux_sym_294 (∀ j, ∑ q, aux_sym_4293 aux_sym_5829 (y.1 q) j ≤ p.σ) * ∏ q, M (y.1 q) (x q) (y.2 q)
  have hN x : ∑ y, aux_sym_2804 p.aux_sym_2504.D (N x y) ≤ 2 ^ (p.Q * m) := by
    refine le_trans (sum_le_sum fun y _ => ?_) (sum_prod_le_of_card_lem_2 hQ fun q => hn (x q))
    exact aux_le_lem_1846.trans ((mul_le_of_le_one_left (aux_sym_6881 _ _) (aux_le_lem_3759 _)).trans (prod_le_of_finset_lem_17 _ _))
  have aux_sym_2768 := sum_prod_of_card_lem_5 (H := p.aux_sym_2504.H) (c := p.c + p.Q * m) (u := p.Q * u)
    (fun y : (Q → X) × (Q → R → F) × (Q → A) => L y.1 * N y.1 y.2)
    (fun y (v : Q × U) => I (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2)
    (fun y v => g (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2) h1 h2 h3
    (fun y => ((hL _).mono le_rfl (Nat.le_add_right ..)).mul ((AuxNs5954.aux_sym_294 _).aux_sym_2.mul (AuxNs6840.aux_decl_100 fun q _ => hM _ _ _)))
    (by rw [Fintype.sum_prod_type]; exact sum_le_lem_113 (L := L) (M := N) hn' hN) (fun y v => hg _ _ _ _)
    (by rw [Fintype.card_prod]; exact Nat.mul_le_mul hQ hU) hc ht
  refine (AuxNs1940.trans (H.2 Q hQ L hL hn') ?_).mono (ε := _ + 2 / 2 ^ p.aux_sym_2504.s) (le_of_eq (by push_cast; ring))
  rw [← add_assoc]
  convert aux_sym_2768 using 2
  · simp only [hV, N, ← sum_prod_eq_lem_34, prod_mul_distrib, Fintype.sum_prod_type, Fintype.prod_prod_type, mul_sum,
      mul_assoc]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_assoc, ← mul_sum]
    congr 1
    have flags (y : (Q → R → F) × (Q → A)) := sum_prod_le_lem_7 p.σ
      (fun v : Q × U => g (y.1 v.1) (x v.1) (y.2 v.1) v.2) (fun v => g' (y.1 v.1) (x v.1) (y.2 v.1) v.2)
      (fun v => hg' _ _ _ _) fun v => hz _ _ _ _
    simp only [flags, sum_iff_lem_17 fun r j e => (H.1 r j e).2]
    refine (sum_eq_lem_117 fun (κ : Q → R → F) (β : Q × U → Bool ⊕ B → F) =>
      aux_sym_294 ((∀ j, ∑ q, aux_sym_4293 aux_sym_5829 (κ q) j ≤ p.σ) ∧ ∀ c, #{v | β v (.inl c) = 1} ≤ p.σ) *
        ∏ q, ∑ a, M (κ q) (x q) a * ∏ u, g' (κ q) (x q) a u (β (q, u))).trans ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun κ _ => ?_
    simp only [N, ← sum_prod_eq_lem_34, prod_mul_distrib, Fintype.prod_prod_type, mul_sum, ← aux_eq_lem_2442]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun β _ => by ring
theorem rw (H : AuxNs62 p k f aux_sym_5829 V) {Z T Y Q : Type} [Fintype Z] [Fintype T] [Fintype Y] [Fintype Q] {h c m : ℕ}
    (hQ : card Q ≤ p.Q) (M : Z → T → T → Y → aux_sym_7418) (r : Z → T → T → Y → Q → X)
    (he : ∀ z a b y, AuxNs6840 0 p.i₀ (M z a b y)) (hn : ∀ z a b, ∑ y, aux_sym_2804 p.aux_sym_2504.D (M z a b y) ≤ 2 ^ m) (hc : c + m ≤ p.c) :
    aux_sym_4500 p.aux_sym_2504 h p.i₀ k c (fun z a b => ∑ y, M z a b y * ∏ q, f (r z a b y q))
      fun z a b => ∑ y, M z a b y * ∑ κ : Q → R → F, aux_sym_294 (∀ j, ∑ q, aux_sym_4293 aux_sym_5829 (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (r z a b y q) := by
  refine fun _ _ _ _ n L hL => .aux_lem_27309 (hL.aux_le_lem_2798 ..) fun xl aux_sym_9032 => ?_
  have := H.2 Q hQ (sumDef_157 (fun q : (Z × T × T) × Y => L xl aux_sym_9032 q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2)
    fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) (aux_lem_19017 (fun _ => (hL.aux_sym_2 _ _ _ _ _).mul (he _ _ _ _)) _)
    ((sum_le_lem_223 _ _).trans ((hL.aux_lem_467 hn xl aux_sym_9032).trans (pow_le_pow_right₀ one_le_two hc)))
  rw [sum_eq_lem_455, sum_eq_lem_455] at this
  rwa [sum_eq_lem_752, sum_eq_lem_752]
end AuxNs62

end
end aux_sym_4249.AuxNs385
