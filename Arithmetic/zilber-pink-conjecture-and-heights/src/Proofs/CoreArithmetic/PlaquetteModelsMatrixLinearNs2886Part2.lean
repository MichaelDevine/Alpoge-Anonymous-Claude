module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic2562Part2
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs2664Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2
structure MatrixLinearNs2886 (l : ℕ) where
  combinatoricsGraphDef_198 : Type
  ArtinGaloisNs1916 : combinatoricsGraphDef_198 → Type
  [core_arithmetic_le_lem_4728 : Fintype combinatoricsGraphDef_198] [core_arithmetic_le_lem_2850 : ∀ k, Fintype (ArtinGaloisNs1916 k)]
  base : ∀ k, (ArtinGaloisNs1916 k → ArtinGaloisJoinNs l) → ConvexMeasureNs1494
attribute [instance] MatrixLinearNs2886.core_arithmetic_le_lem_4728 MatrixLinearNs2886.core_arithmetic_le_lem_2850
def MatrixLinearNs2886.ArtinGaloisNs1958 {l} (𝓜 : MatrixLinearNs2886 l) (Λ : Type) (f : (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) : Prop :=
  ∃ (k : 𝓜.combinatoricsGraphDef_198) (arg : 𝓜.ArtinGaloisNs1916 k → Option Λ) (sh : 𝓜.ArtinGaloisNs1916 k → BitHypercube l),
    ∀ a, f a = 𝓜.base k fun r p => (arg r).elim 0 a (p + sh r)
def CoreArithmeticNs2546 {R N : Type} (m S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    card I ≤ m ∧ (∀ ω, ν ω = dec (μ ω)) ∧ CoreArithmeticNs2252 S μ
def IsSaturated {T W : Type} [Zero W] (x : T → W) : Option (Option T) → W → Prop
  | none, w => w = 0
  | some none, _ => True
  | some (some t), w => w = x t

namespace CoreArithmeticNs214
variable {R R' N α ι : Type} {M S M' S' c c' : ℕ} {ν : (R → F) → N}

def CoreArithmeticNs16 (M S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    2 ^ card I ≤ M ∧ (∀ ω, ν ω = dec (μ ω)) ∧ CoreArithmeticNs2252 S μ
lemma CoreArithmeticNs16.mono (h : CoreArithmeticNs16 M S ν) (h1 : M ≤ M') (h2 : S ≤ S') : CoreArithmeticNs16 M' S' ν :=
  let ⟨I, i, μ, dec, a, b, c⟩ := h; ⟨I, i, μ, dec, a.trans h1, b, tensor_liouville_eq_lem_548 c h2⟩
lemma CoreArithmeticNs16.map (h : CoreArithmeticNs16 M S ν) (g : N → α) : CoreArithmeticNs16 M S fun ω => g (ν ω) :=
  let ⟨I, i, μ, dec, a, b, c⟩ := h; ⟨I, i, μ, g ∘ dec, a, fun ω => congrArg g (b ω), c⟩
lemma CoreArithmeticNs16.comp (h : CoreArithmeticNs16 M S ν) (r : R → R') : CoreArithmeticNs16 M S fun ω => ν fun i => ω (r i) :=
  let ⟨I, i, μ, dec, a, b, c⟩ := h
  ⟨I, i, fun ω => μ fun j => ω (r j), dec, a, fun _ => b _, tensor_liouville_eq_lem_614 c (Sum.map r id)⟩
lemma CoreArithmeticNs16.const (n : N) : CoreArithmeticNs16 1 0 fun _ : R → F => n :=
  ⟨Empty, inferInstance, fun _ => nofun, fun _ => n, by simp, fun _ => rfl,
    tensor_liouville_eq_lem_960 tensor_liouville_eq_lem_76 fun _ => core_arithmetic_eq_zero_lem_194 (funext nofun)⟩
lemma CoreArithmeticNs16.coreArithmeticDef_34 [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, CoreArithmeticNs16 M S (ν i)) :
    CoreArithmeticNs16 (M ^ card ι) (card ι * S) fun ω i => ν i ω := by
  unfold CoreArithmeticNs16 at h; choose I _ μ dec h1 h2 h3 using h
  refine ⟨Σ i, I i, inferInstance, fun ω k => μ k.1 ω k.2, fun b i => dec i fun a => b ⟨i, a⟩,
    ?_, fun ω => funext fun i => h2 i ω, ?_⟩
  · rw [Fintype.card_sigma, ← prod_pow_eq_pow_sum]
    exact (prod_le_pow_card _ _ _ fun i _ => h1 i).trans_eq (by simp)
  · refine tensor_liouville_eq_lem_960 (card_eq_lem_458 fun i => tensor_liouville_eq_lem_614 (h3 i) (Sum.map id (Sigma.mk i))) fun x => core_arithmetic_eq_lem_7614 ?_
    simp [funext_iff, Sigma.forall]
lemma CoreArithmeticNs16.mvpoly_poly_eq_lem_28 {ν' : (R → F) → α} (h : CoreArithmeticNs16 M S ν) (h' : CoreArithmeticNs16 M' S' ν') :
    CoreArithmeticNs16 (M * M') (S + S') fun ω => (ν ω, ν' ω) := by
  obtain ⟨I, _, μ, dec, h1, h2, h3⟩ := h
  obtain ⟨I', _, μ', matrix_linear_eq_zero_lem_1628, h_eq_hyp_8490, h2', h_eq_hyp_9622⟩ := h'
  refine ⟨I ⊕ I', inferInstance, fun ω => Sum.elim (μ ω) (μ' ω),
    fun b => (dec (b ∘ Sum.inl), matrix_linear_eq_zero_lem_1628 (b ∘ Sum.inr)), ?_, fun ω => Prod.ext (h2 ω) (h2' ω), ?_⟩
  · rw [Fintype.card_sum, pow_add]; exact Nat.mul_le_mul h1 h_eq_hyp_8490
  · exact tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_614 h3 (Sum.map id Sum.inl)) (tensor_liouville_eq_lem_614 h_eq_hyp_9622 (Sum.map id Sum.inr)))
      fun x =>
      core_arithmetic_eq_lem_7614 (by simp [funext_iff, Sum.forall])
lemma CoreArithmeticNs16.core_arithmetic_prop_lem_8 [Fintype ι] (h : CoreArithmeticNs16 M S ν) (r : ι → Option R) (f : ι → N → F → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    CoreArithmeticNs16 (2 ^ (w + 1)) (S + 400 * (card ι + 1) * M * 2 ^ (w + 1)) fun ω =>
            ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  obtain ⟨I, _, μ, dec, hI, hν, hμ⟩ := h
  refine ⟨Fin (w + 1), inferInstance, _, matrixDef_726, by simp, fun ω => (abs_le_lem_134 (hw _ _)).symm, ?_⟩
  have hg : CoreArithmeticNs2252 S fun x : R ⊕ Fin (w + 1) → F => μ fun i => x (Sum.inl i) :=
    tensor_liouville_eq_lem_614 hμ (Sum.map Sum.inl id)
  have core_arithmetic_eq_lem_15176 (x : (R ⊕ Fin (w + 1)) ⊕ I → F) j :
      f j (dec fun i => x (Sum.inr i)) ((r j).elim 0 fun i => x (Sum.inl (Sum.inl i))) <
        2 ^ (w + 1) :=
    (single_le_sum (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw _ fun _ => _)
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (CoreArithmeticNs2252.use hg <| core_arithmetic_eq_lem_13424 (G := ι) core_arithmetic_eq_lem_15176
    (p := fun x V => matrixDef_726 (fun k => x (Sum.inl (Sum.inr k))) = ∑ j, V j)
    (card_eq_lem_458 fun j => core_arithmetic_prop_lem_2562 (K := Option (I ⊕ Fin (w + 1)))
      (g := fun y k => k.elim ((r j).elim 0 fun i => y (Sum.inl (Sum.inl (Sum.inl i))))
        (Sum.elim (fun i => y (Sum.inl (Sum.inr i))) fun k => y (Sum.inr (j, k))))
      (by rintro (_ | _ | _) <;> (try cases r j) <;> first | exact LinearRecurrenceNs152.polynomialRingsDef_42 _ | exact LinearRecurrenceNs152.const 0)
      fun z => propIndicator (matrixDef_726 (fun k => z (some (Sum.inr k))) =
        f j (dec fun i => z (some (Sum.inl i))) (z none)))
    (sum_eq_lem_190 (fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)) ?_) fun x => ?_
  · have h1 := Nat.lt_two_pow_self (n := card I)
    have h2 := Nat.lt_two_pow_self (n := w + 1)
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ, pow_add]
    generalize 2 ^ card I = a at *; generalize 2 ^ (w + 1) = t at *; generalize card ι = n
    have := Nat.le_mul_of_pos_left t (show 0 < M by omega)
    nlinarith [Nat.mul_le_mul_left n (Nat.mul_le_mul_right t hI), Nat.mul_le_mul_left n this,
      Nat.mul_le_mul_left n h2, Nat.le_mul_of_pos_right M (show 0 < t by omega)]
  · simp only [hν]
    exact core_arithmetic_eq_lem_7614 ⟨fun e => (congrArg matrixDef_726 e).trans (abs_le_lem_134 (hw _ _)), core_arithmetic_eq_lem_9354⟩

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : CoreArithmeticNs104 (Fin z) z}
lemma core_arithmetic_le_lem_6024 (h : c ≤ c') : Γ.matrix_linear_le_lem_4 c ≤ Γ.matrix_linear_le_lem_4 c' := combinatorics_graph_le_lem_2542 h
lemma core_arithmetic_le_lem_602 (n) : n * Γ.matrix_linear_le_lem_4 c ≤ Γ.matrix_linear_le_lem_4 (n + c) := core_arithmetic_le_lem_6694 n
lemma core_arithmetic_le_lem_1618 {a b} (h : a ≤ Γ.matrix_linear_le_lem_4 c) (h' : b ≤ Γ.matrix_linear_le_lem_4 c') : a + b ≤ Γ.matrix_linear_le_lem_4 (2 + (c + c')) := core_arithmetic_le_lem_6606 h h'
lemma core_arithmetic_le_lem_266 : z ^ c ≤ Γ.matrix_linear_le_lem_4 c := core_arithmetic_le_lem_4752
def CoreArithmeticNs1426 (Γ : CoreArithmeticNs104 (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := CoreArithmeticNs16 (z ^ (c + 2)) (Γ.matrix_linear_le_lem_4 c) ν
def CoreArithmeticNs2670 (Γ : CoreArithmeticNs104 (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := CoreArithmeticNs16 (Γ.matrix_linear_le_lem_4 c) (Γ.matrix_linear_le_lem_4 c) ν
lemma CoreArithmeticNs1426.mono (h : CoreArithmeticNs1426 Γ c ν) (hc : c ≤ c') : CoreArithmeticNs1426 Γ c' ν := CoreArithmeticNs16.mono h (core_arithmetic_le_lem_1202 (by omega)) (core_arithmetic_le_lem_6024 hc)
lemma CoreArithmeticNs2670.mono (h : CoreArithmeticNs2670 Γ c ν) (hc : c ≤ c') : CoreArithmeticNs2670 Γ c' ν := CoreArithmeticNs16.mono h (core_arithmetic_le_lem_6024 hc) (core_arithmetic_le_lem_6024 hc)
lemma CoreArithmeticNs1426.core_arithmetic_eq_lem_3926 (h : CoreArithmeticNs1426 Γ c ν) : CoreArithmeticNs2670 Γ (c + 2) ν := CoreArithmeticNs16.mono h core_arithmetic_le_lem_266 (core_arithmetic_le_lem_6024 (by omega))
lemma CoreArithmeticNs2670.up (h : CoreArithmeticNs2670 Γ c ν) : CoreArithmeticNs2670 (Γ.up c) 0 ν :=
  CoreArithmeticNs16.mono h (by simp [CoreArithmeticNs104.up, CoreArithmeticNs104.matrix_linear_le_lem_4]) (by simp [CoreArithmeticNs104.up, CoreArithmeticNs104.matrix_linear_le_lem_4])
lemma CoreArithmeticNs1426.map (h : CoreArithmeticNs1426 Γ c ν) (g : N → α) : CoreArithmeticNs1426 Γ c fun ω => g (ν ω) := CoreArithmeticNs16.map h g
lemma CoreArithmeticNs1426.congr (h : CoreArithmeticNs1426 Γ c ν) {ν'} (e : ∀ ω, ν' ω = ν ω) : CoreArithmeticNs1426 Γ c ν' := by
  rwa [show ν' = ν from funext e]
lemma CoreArithmeticNs1426.comp (h : CoreArithmeticNs1426 Γ c ν) (r : R → R') : CoreArithmeticNs1426 Γ c fun ω => ν fun i => ω (r i) := CoreArithmeticNs16.comp h r
lemma CoreArithmeticNs1426.const (n : N) : CoreArithmeticNs1426 Γ c fun _ : R → F => n :=
  (CoreArithmeticNs16.const n).mono (Nat.one_le_pow _ _ (by have := hz.out; omega)) (Nat.zero_le _)
lemma CoreArithmeticNs1426.coreArithmeticDef_34 [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, CoreArithmeticNs1426 Γ c (ν i)) :
    CoreArithmeticNs1426 Γ (card ι * (c + 2) + c) fun ω i => ν i ω :=
  (CoreArithmeticNs16.coreArithmeticDef_34 h).mono (by rw [← pow_mul]; exact core_arithmetic_le_lem_1202 (by nlinarith)) ((core_arithmetic_le_lem_602 _).trans (core_arithmetic_le_lem_6024 (by nlinarith)))
lemma CoreArithmeticNs1426.mvpoly_poly_eq_lem_28 {ν' : (R → F) → α} (h : CoreArithmeticNs1426 Γ c ν) (h' : CoreArithmeticNs1426 Γ c' ν') :
    CoreArithmeticNs1426 Γ (2 + (c + c')) fun ω => (ν ω, ν' ω) :=
  (CoreArithmeticNs16.mvpoly_poly_eq_lem_28 h h').mono (by rw [← pow_add]; exact core_arithmetic_le_lem_1202 (by omega)) (core_arithmetic_le_lem_1618 le_rfl le_rfl)
lemma CoreArithmeticNs1426.sum' [Fintype ι] (h : CoreArithmeticNs1426 Γ c ν) (r : ι → Option R) (f : ι → N → F → ℕ)
    (hι : CoreArithmeticNs3798 z c' ι) {m : ℕ} (hm : m ≤ z ^ c') (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) ≤ m)
    (h0 : 0 < m) :
    CoreArithmeticNs16 (2 * m) (Γ.matrix_linear_le_lem_4 (2 * c + 2 * c' + 410)) fun ω => ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  have h2 : 2 ^ (Nat.log 2 m + 1) ≤ 2 * m := by
    have := Nat.pow_log_le_self 2 h0.ne'; rw [pow_succ]; omega
  exact (CoreArithmeticNs16.core_arithmetic_prop_lem_8 h r f (Nat.log 2 m) fun n b =>
    (hw n b).trans_lt (Nat.lt_pow_succ_log_self one_lt_two m)).mono h2 <|
    (core_arithmetic_le_lem_1618 le_rfl ((abs_eq_lem_82 (abs_eq_lem_82 (abs_eq_lem_82 (core_arithmetic_le_lem_1094 400) (core_arithmetic_le_lem_4540 hι (pow_zero z).ge)) le_rfl)
    (h2.trans (abs_eq_lem_82 (core_arithmetic_le_lem_1094 2) hm))).trans core_arithmetic_le_lem_266)).trans (core_arithmetic_le_lem_6024 (by omega))
lemma CoreArithmeticNs1426.card_le_of_mvpoly_poly_lem_20 [Fintype ι] (h : CoreArithmeticNs1426 Γ c ν) (r : ι → R) (p : ι → N → F → Prop) (hι : CoreArithmeticNs3798 z c' ι) :
    CoreArithmeticNs1426 Γ (2 * c + 2 * c' + 410) fun ω => #{j | p j (ν ω) (ω (r j))} :=
  CoreArithmeticNs1426.congr ((h.sum' (fun j => some (r j)) (fun j n b => if p j n b then 1 else 0) hι le_rfl
    (fun n b => by simpa using (card_filter_le _ _).trans hι) (by have := hz.out; positivity)).mono
    ((abs_eq_lem_82 (core_arithmetic_le_lem_1094 2) le_rfl).trans (core_arithmetic_le_lem_1202 (by omega))) le_rfl) fun _ => card_filter _ _
lemma CoreArithmeticNs1426.core_arithmetic_eq_lem_110 (r : R) : CoreArithmeticNs1426 Γ 412 fun ω => ω r := by
  refine CoreArithmeticNs1426.congr ((((CoreArithmeticNs1426.const (c := 0) ()).card_le_of_mvpoly_poly_lem_20 (c' := 0) (fun _ : Unit => r)
    (fun _ _ t => t = 1) (by simp [CoreArithmeticNs3798])).map fun k : ℕ => (k : F)).mono (by omega)) fun ω => ?_
  rcases (by decide : ∀ t : F, t = 0 ∨ t = 1) (ω r) with e | e <;> simp [e]
lemma CoreArithmeticNs1426.up {n : (R → F) → ℕ} (h : CoreArithmeticNs1426 Γ c n) (hn : ∀ ω, n ω ≤ z) (hc : 2 * c + 412 ≤ c') :
    CoreArithmeticNs1426 (Γ.up c') 0 n := by
  have := hz.out
  refine CoreArithmeticNs1426.congr ((h.sum' (c' := 1) (m := z) (fun _ : Unit => none) (fun _ k _ => min k z)
    (by simp [CoreArithmeticNs3798]; omega) (by simp) (by simp) (by omega)).mono (by rw [zero_add, sq]; nlinarith)
    ((core_arithmetic_le_lem_6024 (by omega)).trans (by simp [CoreArithmeticNs104.up, CoreArithmeticNs104.matrix_linear_le_lem_4]))) fun ω => by simp [min_eq_left (hn ω)]
lemma CoreArithmeticNs2670.computable_eq_lem_50 {p : (R → F) → Prop} (h : CoreArithmeticNs2670 Γ c ν) (hp : CoreArithmeticNs1426 Γ c' p) (g : N → α) (d : α) :
    CoreArithmeticNs2670 Γ (c + 2 * c' + 414) fun ω => if p ω then g (ν ω) else d := by
  have hs := hp.sum' (c' := 0) (fun _ : Unit => none) (fun _ q _ => if q then 1 else 0)
    (by simp [CoreArithmeticNs3798])
    (by simp) (fun q _ => by by_cases hq : q <;> simp [hq]) one_pos
  rw [show (fun ω => if p ω then g (ν ω) else d) = fun ω =>
    if (∑ _ : Unit, if p ω then 1 else 0) = 1 then g (ν ω) else d from
    funext fun ω => by simp]
  exact ((hs.mvpoly_poly_eq_lem_28 h).map fun q => if q.1 = 1 then g q.2 else d).mono
    ((core_arithmetic_le_lem_602 2).trans (core_arithmetic_le_lem_6024 (by omega)))
    ((core_arithmetic_le_lem_1618 le_rfl le_rfl).trans (core_arithmetic_le_lem_6024 (by omega)))

end CoreArithmeticNs214
end
end PlacedTensorLiouville.PlaquetteModels
