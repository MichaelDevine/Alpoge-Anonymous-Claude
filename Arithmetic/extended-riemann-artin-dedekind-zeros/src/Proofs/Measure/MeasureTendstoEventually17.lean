module

public import Proofs.Measure.MeasureIntegralFilterLe4
import Proofs.Measure.MeasurableMeasureIntegralEq48

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

open aux_sym_10020
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, aux_sym_7861 (L i)] {N : Type u}
  [aux_sym_7861 N]
def aux_sym_6440.AuxNs2532 (𝒰 : Ultrafilter I) (x : ∀ i, aux_sym_6440 (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).aux_decl_133 A) ≤ ε
namespace aux_sym_7861.AuxNs398
variable (U : aux_sym_7861.AuxNs398 𝒰 L N)
theorem i_inf_mem_lem_3 {x : ∀ i, aux_sym_6440 (L i)} (h : aux_sym_6440.AuxNs2532 𝒰 x) :
    AuxNs639 fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b :=
  AuxNs6010.aux_lem_1926 U h
open Classical in
def aux_decl_25 (x : ∀ i, aux_sym_6440 (L i)) : aux_sym_6440 N :=
  if h : aux_sym_6440.AuxNs2532 𝒰 x then
    aux_sym_6440.aux_decl_157 (fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b) (U.i_inf_mem_lem_3 h)
  else 0
variable {x y : ∀ i, aux_sym_6440 (L i)}
theorem aux_sym_3316 (h : aux_sym_6440.AuxNs2532 𝒰 x) (a : ℝ) :
    (U.aux_decl_25 x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  rw [aux_decl_25, dif_pos h]
private theorem aux_lem_28269 (h : aux_sym_6440.AuxNs2532 𝒰 x) : AuxNs6010.AuxNs2594 U x (U.aux_decl_25 x) :=
  ⟨h, U.aux_sym_3316 h⟩
private theorem aux_eq_lem_283 {z : aux_sym_6440 N} (h : AuxNs6010.AuxNs2594 U x z) :
    aux_sym_6440.AuxNs2532 𝒰 x ∧ U.aux_decl_25 x = z :=
  ⟨h.aux_sym_6996, (U.aux_lem_28269 h.aux_sym_6996).aux_lem_392 h⟩
theorem eq_of_eventually_lem_4 (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : U.aux_decl_25 x = U.aux_decl_25 y := by
  by_cases hx : aux_sym_6440.AuxNs2532 𝒰 x
  · exact (U.aux_eq_lem_283 ((U.aux_lem_28269 hx).congr h)).2.symm
  · have hy : ¬aux_sym_6440.AuxNs2532 𝒰 y := fun hy => hx (AuxNs6010.AuxNs2532.congr hy (h.mono fun _ => Eq.symm))
    rw [aux_decl_25, aux_decl_25, dif_neg hx, dif_neg hy]
theorem tendsto_nhds_lem_260 (hx : aux_sym_6440.AuxNs2532 𝒰 x) (hy : aux_sym_6440.AuxNs2532 𝒰 y) :
    Tendsto (fun i => aux_sym_6129 (x i) (y i)) 𝒰 (𝓝 (aux_sym_6129 (U.aux_decl_25 x) (U.aux_decl_25 y))) :=
  (U.aux_lem_28269 hx).tendsto_nhds_lem_260 (U.aux_lem_28269 hy)
theorem tendsto_nhds_lem_268 (hx : aux_sym_6440.AuxNs2532 𝒰 x) (hy : aux_sym_6440.AuxNs2532 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.aux_decl_25 x) (U.aux_decl_25 y))) :=
  (U.aux_lem_28269 hx).tendsto_nhds_lem_268 (U.aux_lem_28269 hy)
theorem tendsto_nhds_lem_254 (hx : aux_sym_6440.AuxNs2532 𝒰 x) :
    Tendsto (fun i => aux_sym_2804 (x i)) 𝒰 (𝓝 (aux_sym_2804 (U.aux_decl_25 x))) :=
  (U.aux_lem_28269 hx).tendsto_nhds_lem_254
theorem tendsto_nhds_lem_186 (hx : aux_sym_6440.AuxNs2532 𝒰 x) : Tendsto (fun i => (x i).aux_sym_181) 𝒰 (𝓝 (U.aux_decl_25 x).aux_sym_181) :=
  (U.aux_lem_28269 hx).tendsto_nhds_lem_186
theorem _root_.aux_sym_4249.aux_sym_6440.AuxNs2532.aux_lem_250 (A : ℝ≥0)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x i).aux_decl_133 A = x i) : aux_sym_6440.AuxNs2532 𝒰 x :=
  fun ε hε => ⟨A, h.mono fun i hi => by rw [hi, dist_self]; exact hε.le⟩
theorem _root_.aux_sym_4249.aux_sym_6440.AuxNs2532.aux_lem_546
    (h : ∀ ε > 0, ∃ y, aux_sym_6440.AuxNs2532 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) :
    aux_sym_6440.AuxNs2532 𝒰 x :=
  AuxNs6010.AuxNs2532.aux_lem_546 h
theorem _root_.aux_sym_4249.aux_sym_6440.AuxNs2532.aux_lem_19640 {L' : I → Type u} [∀ i, aux_sym_7861 (L' i)] {x' : ∀ i, aux_sym_6440 (L' i)}
    (hx : aux_sym_6440.AuxNs2532 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).aux_decl_3 = (x i).aux_decl_3) : aux_sym_6440.AuxNs2532 𝒰 x' :=
  AuxNs6010.AuxNs2532.aux_lem_19640 hx h
theorem _root_.aux_sym_4249.aux_sym_6440.AuxNs2532.of_measure_eventually_lem {μ : Measure ℝ}
    (h : ∀ᶠ i in (𝒰 : Filter I), (x i).aux_decl_3 = μ) : aux_sym_6440.AuxNs2532 𝒰 x :=
  AuxNs6010.AuxNs2532.of_measure_eventually_lem h
theorem aux_eq_lem_11431 (hx : aux_sym_6440.AuxNs2532 𝒰 x) (hy : aux_sym_6440.AuxNs2532 𝒰 y) :
    aux_sym_6440.AuxNs2532 𝒰 (fun i => x i ⊞₂ y i) ∧ U.aux_decl_25 (fun i => x i ⊞₂ y i) = U.aux_decl_25 x ⊞₂ U.aux_decl_25 y :=
  U.aux_eq_lem_283 ((U.aux_lem_28269 hx).box (U.aux_lem_28269 hy))
theorem of_nnreal_lem_300 (hx : aux_sym_6440.AuxNs2532 𝒰 x) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    aux_sym_6440.AuxNs2532 𝒰 (fun i => t i • x i) ∧ U.aux_decl_25 (fun i => t i • x i) = τ • U.aux_decl_25 x :=
  U.aux_eq_lem_283 ((U.aux_lem_28269 hx).smul ht)
theorem eq_of_tendsto_nhds_lem_9 (hx : aux_sym_6440.AuxNs2532 𝒰 x) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    aux_sym_6440.AuxNs2532 𝒰 (fun i => (x i).aux_sym_366 (c i)) ∧
      U.aux_decl_25 (fun i => (x i).aux_sym_366 (c i)) = (U.aux_decl_25 x).aux_sym_366 γ :=
  U.aux_eq_lem_283 ((U.aux_lem_28269 hx).aux_sym_366 hc)
theorem aux_eq_lem_1514 (S : ∀ i, L i) :
    aux_sym_6440.AuxNs2532 𝒰 (fun i => aux_sym_6440.aux_sym_294 (S i)) ∧ U.aux_decl_25 (fun i => aux_sym_6440.aux_sym_294 (S i)) = aux_sym_6440.aux_sym_294 (U.cls S) :=
  U.aux_eq_lem_283 (AuxNs6010.AuxNs2594.aux_sym_294 U S)
theorem aux_lem_315 (c : ℝ) : aux_sym_6440.AuxNs2532 𝒰 (fun i => (aux_sym_6440.const c : aux_sym_6440 (L i))) ∧
    U.aux_decl_25 (fun _ => aux_sym_6440.const c) = aux_sym_6440.const c :=
  U.aux_eq_lem_283 (AuxNs6010.AuxNs2594.const U c)
theorem eq_of_nnreal_lem_91 (hx : aux_sym_6440.AuxNs2532 𝒰 x) (A : ℝ≥0) :
    U.aux_decl_25 (fun i => (x i).aux_decl_133 A) = (U.aux_decl_25 x).aux_decl_133 A :=
  (U.aux_eq_lem_283 ((U.aux_lem_28269 hx).aux_decl_133 A)).2
theorem aux_eq_lem_5830 {L' : I → Type u} [∀ i, aux_sym_7861 (L' i)] {N' : Type u} [aux_sym_7861 N']
    (U' : aux_sym_7861.AuxNs398 𝒰 L' N') (f : ∀ i, L i →o L' i) (aux_sym_6589 : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N') (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) (hx : aux_sym_6440.AuxNs2532 𝒰 x) :
    aux_sym_6440.aux_decl_211 F hV hT (U.aux_decl_25 x) = U'.aux_decl_25 fun i => aux_sym_6440.aux_decl_211 (f i) (aux_sym_6589 i) (ht i) (x i) :=
  (U'.aux_eq_lem_283 ((U.aux_lem_28269 hx).aux_decl_211 U' f aux_sym_6589 ht F hV hT hF)).2.symm
theorem aux_eq_lem_3521 {L₀ : Type*} [aux_sym_7861 L₀] (f : ∀ i, L₀ →o L i) (aux_sym_6589 : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : aux_sym_6440 L₀) :
    aux_sym_6440.aux_decl_211 F hV hT z = U.aux_decl_25 fun i => aux_sym_6440.aux_decl_211 (f i) (aux_sym_6589 i) (ht i) z :=
  (U.aux_eq_lem_283 (AuxNs6010.AuxNs2594.aux_lem_51 f aux_sym_6589 ht F hV hT hF z)).2.symm
theorem aux_lem_17194 (C : ℝ) (_h : ∀ i, aux_sym_127 (L i) ≤ C) : ∃ lim : (∀ i, aux_sym_6440 (L i)) → aux_sym_6440 N,
    ∀ x y, (∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I),
        dist (x i) ((x i).aux_decl_133 A) ≤ ε ∧ dist (y i) ((y i).aux_decl_133 A) ≤ ε) →
      aux_sym_6129 (lim x) (lim y) = aux_sym_10758 𝒰 (fun i => aux_sym_6129 (x i) (y i)) ∧
        lim (fun i => x i ⊞₂ y i) = lim x ⊞₂ lim y ∧
      ∀ a, (lim x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  refine ⟨U.aux_decl_25, fun x y h => ?_⟩
  have hx : aux_sym_6440.AuxNs2532 𝒰 x := fun ε hε => (h ε hε).imp fun _ hA => hA.mono fun _ hi => hi.1
  have hy : aux_sym_6440.AuxNs2532 𝒰 y := fun ε hε => (h ε hε).imp fun _ hA => hA.mono fun _ hi => hi.2
  exact ⟨(aux_eq_lem_6276 (U.tendsto_nhds_lem_260 hx hy)).symm, (U.aux_eq_lem_11431 hx hy).2, U.aux_sym_3316 hx⟩
end aux_sym_7861.AuxNs398

end aux_sym_4249
