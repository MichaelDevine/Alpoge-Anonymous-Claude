module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixInjEq
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleTendstoConvexMeasureEq

@[expose] public section

open Filter Topology
open scoped ENNReal PlacedTensorLiouville.CoreArithmeticTendstoNs
noncomputable section
namespace PlacedTensorLiouville
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

namespace CoreArithmeticNs3316
variable {R : Type} [CommRing R] {A : Type} {M : CoreArithmeticNs3872.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def matrix_linear_prop_lem_2 (U V : A → M.toCoreArithmeticNs170.Sub Unit) (ι : Type) [Fintype ι] : Set (M.toCoreArithmeticNs170.Sub ι × M.toCoreArithmeticNs170.Sub ι) :=
  closure (Set.range fun e : CoreArithmeticNs3316 R A ι => (e.eval U, e.eval V))

def core_arithmetic_eq_lem_154 (U : A → M.toCoreArithmeticNs170.Sub Unit) (ι : Type) [Fintype ι] : Set (M.toCoreArithmeticNs170.Sub ι) := {S | (S, S) ∈ matrix_linear_prop_lem_2 U U ι}

def CoreArithmeticNs1370 (U V : A → M.toCoreArithmeticNs170.Sub Unit) : Prop :=
  ∀ (ι : Type) [Fintype ι] (e e' : CoreArithmeticNs3316 R A ι), M.rel (e.eval V) (e'.eval V) = M.rel (e.eval U) (e'.eval U)

variable {U V : A → M.toCoreArithmeticNs170.Sub Unit} {S S' T T' : M.toCoreArithmeticNs170.Sub ι} {B B' : M.toCoreArithmeticNs170.Sub κ}

theorem core_arithmetic_mem_lem_324 (e : CoreArithmeticNs3316 R A ι) : (e.eval U, e.eval V) ∈ matrix_linear_prop_lem_2 U V ι := subset_closure ⟨e, rfl⟩

theorem core_arithmetic_mem_lem_1162 (a : A) : ((U a).pow ι, (V a).pow ι) ∈ matrix_linear_prop_lem_2 U V ι := by
  obtain ⟨e, he⟩ := fin_place_eq_of_prime_spectrum_lem.{u} (R := R) a ι
  simpa only [he] using e.core_arithmetic_mem_lem_324 (U := U) (V := V)

theorem tendsto_eq_lem_10 : (S, S') ∈ matrix_linear_prop_lem_2 U V ι ↔ ∃ e : ℕ → CoreArithmeticNs3316 R A ι,
    Tendsto (fun n => (e n).eval U) atTop (𝓝 S) ∧ Tendsto (fun n => (e n).eval V) atTop (𝓝 S') := by
  rw [matrix_linear_prop_lem_2, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨x, hx, h⟩
    choose e he using hx
    obtain rfl : x = fun n => ((e n).eval U, (e n).eval V) := funext fun n => (he n).symm
    exact ⟨e, h.fst_nhds, h.snd_nhds⟩
  · rintro ⟨e, h, h'⟩
    exact ⟨_, fun n => ⟨e n, rfl⟩, h.prodMk_nhds h'⟩

theorem core_arithmetic_mem_lem_726 (h : (S, S') ∈ matrix_linear_prop_lem_2 U V ι) (h' : (B, B') ∈ matrix_linear_prop_lem_2 U V κ) :
    (S.convex_measure_eq_lem_4092 B, S'.convex_measure_eq_lem_4092 B') ∈ matrix_linear_prop_lem_2 U V (ι ⊕ κ) := by
  obtain ⟨e, h₁, h₂⟩ := tendsto_eq_lem_10.1 h
  obtain ⟨e', h₁', h₂'⟩ := tendsto_eq_lem_10.1 h'
  exact tendsto_eq_lem_10.2 ⟨fun n => (e n).convex_measure_eq_lem_4092 (e' n), CoreArithmeticTendstoNs.tendsto_eq_lem_302 h₁ h₁', CoreArithmeticTendstoNs.tendsto_eq_lem_302 h₂ h₂'⟩

theorem core_arithmetic_mem_of_matrix_lem_6 {t : Matrix κ ι R} (ht : CoreArithmeticEvalNs t) (h : (S, S') ∈ matrix_linear_prop_lem_2 U V ι) :
    (S.map t, S'.map t) ∈ matrix_linear_prop_lem_2 U V κ := by
  obtain ⟨e, h₁, h₂⟩ := tendsto_eq_lem_10.1 h
  exact tendsto_eq_lem_10.2 ⟨fun n => (e n).map t ht, CoreArithmeticTendstoNs.matrix_tendsto_eq_lem t h₁, CoreArithmeticTendstoNs.matrix_tendsto_eq_lem t h₂⟩

theorem core_arithmetic_mem_of_matrix_lem_24 (t : Matrix κ ι R) (h : (S, S') ∈ matrix_linear_prop_lem_2 U V ι) (h' : (B, B') ∈ matrix_linear_prop_lem_2 U V κ) :
    (S ⊓ B.tensorLiouvilleDef_10 t, S' ⊓ B'.tensorLiouvilleDef_10 t) ∈ matrix_linear_prop_lem_2 U V ι := by
  obtain ⟨e, h₁, h₂⟩ := tendsto_eq_lem_10.1 h
  obtain ⟨e', h₁', h₂'⟩ := tendsto_eq_lem_10.1 h'
  exact tendsto_eq_lem_10.2 ⟨fun n => .IsMatrixIffPred12 t (e n) (e' n),
    CoreArithmeticTendstoNs.tendsto_eq_lem_8 h₁ (CoreArithmeticTendstoNs.tendsto_eq_of_matrix_lem t h₁'), CoreArithmeticTendstoNs.tendsto_eq_lem_8 h₂ (CoreArithmeticTendstoNs.tendsto_eq_of_matrix_lem t h₂')⟩

theorem core_arithmetic_mem_of_matrix_lem_22 (t : Matrix κ ι R) (h : (S, S') ∈ matrix_linear_prop_lem_2 U V ι) (h' : (B, B') ∈ matrix_linear_prop_lem_2 U V κ) :
    (S.map t ⊔ B, S'.map t ⊔ B') ∈ matrix_linear_prop_lem_2 U V κ := by
  classical
  simpa only [matrix_eq_lem_624, Sub.matrix_eq_lem] using core_arithmetic_mem_of_matrix_lem_6 (matrix_eq_lem_1922 t) (core_arithmetic_mem_lem_726 h h')

theorem core_arithmetic_mem_of_matrix_lem_52 [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (primeSpectrumIdealPrimeDef : t * s = 1)
    (h : (S, S') ∈ matrix_linear_prop_lem_2 U V ι) : (S.tensorLiouvilleDef_10 s, S'.tensorLiouvilleDef_10 s) ∈ matrix_linear_prop_lem_2 U V κ := by
  have hle : ∀ X : M.toCoreArithmeticNs170.Sub ι, X.map t ⊓ X.tensorLiouvilleDef_10 s = X.tensorLiouvilleDef_10 s := fun X => inf_eq_right.2 <| by
    rw [← Sub.matrix_eq_lem (X.tensorLiouvilleDef_10 s), ← primeSpectrumIdealPrimeDef, ← Sub.matrix_eq_lem_46]
    exact matrix_le_lem_6 t (matrix_le_lem_4 s X)
  simpa only [hle] using core_arithmetic_mem_of_matrix_lem_24 s (core_arithmetic_mem_of_matrix_lem_6 (matrix_inj_eq_lem_28.2 ⟨s, primeSpectrumIdealPrimeDef⟩) h) h

theorem core_arithmetic_mem_lem_952 (h : (S, S') ∈ matrix_linear_prop_lem_2 U V ι) (h' : (T, T') ∈ matrix_linear_prop_lem_2 U V ι) :
    (S ⊔ T, S' ⊔ T') ∈ matrix_linear_prop_lem_2 U V ι := by
  classical
  simpa only [Sub.matrix_eq_lem] using core_arithmetic_mem_of_matrix_lem_22 1 h h'

theorem core_arithmetic_mem_lem_1018 (h : (S, S') ∈ matrix_linear_prop_lem_2 U V ι) (h' : (T, T') ∈ matrix_linear_prop_lem_2 U V ι) :
    (S ⊓ T, S' ⊓ T') ∈ matrix_linear_prop_lem_2 U V ι := by
  classical
  simpa only [Sub.matrix_eq_lem_2506] using core_arithmetic_mem_of_matrix_lem_24 1 h h'

theorem tendsto_iff_lem_2 (hUV : ∀ a, U a ≤ V a) (h : (S, S') ∈ matrix_linear_prop_lem_2 U V ι) : S ≤ S' :=
  closure_minimal (by rintro _ ⟨e, rfl⟩; exact e.core_arithmetic_le_lem_706 hUV) CoreArithmeticTendstoNs.closed_abs_eq_zero_lem h

theorem artin_galois_iff_lem_860 : S ∈ core_arithmetic_eq_lem_154 U ι ↔ ∃ e : ℕ → CoreArithmeticNs3316 R A ι, Tendsto (fun n => (e n).eval U) atTop (𝓝 S) := by
  simp only [core_arithmetic_eq_lem_154, Set.mem_ofPred_eq, tendsto_eq_lem_10, and_self]

theorem closed_mem_lem_4 : IsClosed (core_arithmetic_eq_lem_154 U ι) := isClosed_closure.preimage (continuous_id.prodMk continuous_id)

theorem core_arithmetic_mem_lem_740 {f : A → A} (h : (S, S') ∈ matrix_linear_prop_lem_2 V (U ∘ f) ι) : S' ∈ core_arithmetic_eq_lem_154 U ι :=
  let ⟨e, _, h₂⟩ := tendsto_eq_lem_10.1 h
  artin_galois_iff_lem_860.2 ⟨fun n => (e n).absDef_136 f, by simpa only [abs_le_lem_1480] using h₂⟩

theorem core_arithmetic_lt_lem_722 (h : S ∈ core_arithmetic_eq_lem_154 U ι) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ e : CoreArithmeticNs3316 R A ι, edist S (e.eval U) < ε := by
  obtain ⟨e, he⟩ := artin_galois_iff_lem_860.1 h
  obtain ⟨n, hn⟩ := (EMetric.tendsto_nhds.1 he ε hε).exists
  exact ⟨e n, by rwa [edist_comm]⟩

namespace CoreArithmeticNs1370

theorem tensor_liouville_eq_of_matrix_lem_4 (hI : CoreArithmeticNs1370 U V) (h : (S, S') ∈ matrix_linear_prop_lem_2 U V ι) (h' : (T, T') ∈ matrix_linear_prop_lem_2 U V ι) :
    M.rel S' T' = M.rel S T := by
  obtain ⟨e, h₁, h₂⟩ := tendsto_eq_lem_10.1 h
  obtain ⟨e', h₁', h₂'⟩ := tendsto_eq_lem_10.1 h'
  exact tendsto_nhds_unique (CoreArithmeticTendstoNs.tendsto_eq_lem_432 h₂ h₂')
    ((CoreArithmeticTendstoNs.tendsto_eq_lem_432 h₁ h₁').congr fun n => (hI ι _ _).symm)

theorem core_arithmetic_eq_lem_210 (hI : CoreArithmeticNs1370 U V) (h : (S, S') ∈ matrix_linear_prop_lem_2 U V ι) (h' : (T, T') ∈ matrix_linear_prop_lem_2 U V ι) :
    edist S' T' = edist S T := by
  rw [CoreArithmeticTendstoNs.core_arithmetic_le_lem_1270, CoreArithmeticTendstoNs.core_arithmetic_le_lem_1270, hI.tensor_liouville_eq_of_matrix_lem_4 h h', hI.tensor_liouville_eq_of_matrix_lem_4 h' h]

theorem val_iff_lem (hI : CoreArithmeticNs1370 U V) (h : (S, S') ∈ matrix_linear_prop_lem_2 U V ι) (h' : (T, T') ∈ matrix_linear_prop_lem_2 U V ι) : S' ≤ T' ↔ S ≤ T :=
  ⟨fun hle => M.strict (hI.tensor_liouville_eq_of_matrix_lem_4 h h' ▸ M.convex_measure_eq_zero_lem_766 hle), fun hle => M.strict (hI.tensor_liouville_eq_of_matrix_lem_4 h h' ▸ M.convex_measure_eq_zero_lem_766 hle)⟩

theorem convex_measure_mem_lem_14 (hI : CoreArithmeticNs1370 U V) (h : (S, S') ∈ matrix_linear_prop_lem_2 U V ι) (h' : (S, T') ∈ matrix_linear_prop_lem_2 U V ι) : S' = T' :=
  le_antisymm ((hI.val_iff_lem h h').2 le_rfl) ((hI.val_iff_lem h' h).2 le_rfl)

theorem core_arithmetic_exists_lem_1040 (hI : CoreArithmeticNs1370 U V) (h : S ∈ core_arithmetic_eq_lem_154 U ι) : ∃ S', (S, S') ∈ matrix_linear_prop_lem_2 U V ι := by
  obtain ⟨e, he⟩ := artin_galois_iff_lem_860.1 h
  have hc : CauchySeq fun n => (e n).eval V := by
    simpa only [EMetric.cauchySeq_iff, hI.core_arithmetic_eq_lem_210 (core_arithmetic_mem_lem_324 _) (core_arithmetic_mem_lem_324 _)] using he.cauchySeq
  obtain ⟨S', hS'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨S', tendsto_eq_lem_10.2 ⟨e, he, hS'⟩⟩

theorem core_arithmetic_mem_lem_264 (hI : CoreArithmeticNs1370 U V) {f : A → A} {S'' : M.toCoreArithmeticNs170.Sub ι} (h : (S, S') ∈ matrix_linear_prop_lem_2 U (U ∘ f) ι)
    (h' : (S', S'') ∈ matrix_linear_prop_lem_2 U V ι) : (S, S'') ∈ matrix_linear_prop_lem_2 U (V ∘ f) ι := by
  obtain ⟨e, h₁, h₂⟩ := tendsto_eq_lem_10.1 h
  refine tendsto_eq_lem_10.2 ⟨e, h₁, ?_⟩
  simp only [← abs_le_lem_1480] at h₂ ⊢
  simpa only [EMetric.tendsto_nhds, hI.core_arithmetic_eq_lem_210 (core_arithmetic_mem_lem_324 _) h'] using h₂
end CoreArithmeticNs1370
end CoreArithmeticNs3316

end PlacedTensorLiouville
