module

public import Proofs.Matrix.MatrixEventuallyFilterIff
public import Proofs.Matrix.MatrixTendstoNhdsLe4

@[expose] public section

open Filter Topology
open scoped ENNReal aux_sym_4249.aux_sym_3498
noncomputable section
namespace aux_sym_4249
universe u
open AuxStruct26 AuxStruct26.Sub

namespace aux_sym_8988
variable {R : Type} [CommRing R] {A : Type} {M : AuxStruct328.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def aux_sym_38 (U V : A → M.toAuxStruct26.Sub Unit) (ι : Type) [Fintype ι] : Set (M.toAuxStruct26.Sub ι × M.toAuxStruct26.Sub ι) :=
  closure (Set.range fun e : aux_sym_8988 R A ι => (e.eval U, e.eval V))

def aux_decl_224 (U : A → M.toAuxStruct26.Sub Unit) (ι : Type) [Fintype ι] : Set (M.toAuxStruct26.Sub ι) := {S | (S, S) ∈ aux_sym_38 U U ι}

def AuxNs2406 (U V : A → M.toAuxStruct26.Sub Unit) : Prop :=
  ∀ (ι : Type) [Fintype ι] (e e' : aux_sym_8988 R A ι), M.rel (e.eval V) (e'.eval V) = M.rel (e.eval U) (e'.eval U)

variable {U V : A → M.toAuxStruct26.Sub Unit} {S S' T T' : M.toAuxStruct26.Sub ι} {B B' : M.toAuxStruct26.Sub κ}

theorem eval_mem_lem_2 (e : aux_sym_8988 R A ι) : (e.eval U, e.eval V) ∈ aux_sym_38 U V ι := subset_closure ⟨e, rfl⟩

theorem aux_mem_lem_2424 (a : A) : ((U a).pow ι, (V a).pow ι) ∈ aux_sym_38 U V ι := by
  obtain ⟨e, he⟩ := aux_lem_5412.{u} (R := R) a ι
  simpa only [he] using e.eval_mem_lem_2 (U := U) (V := V)

theorem tendsto_nhds_iff_lem : (S, S') ∈ aux_sym_38 U V ι ↔ ∃ e : ℕ → aux_sym_8988 R A ι,
    Tendsto (fun n => (e n).eval U) atTop (𝓝 S) ∧ Tendsto (fun n => (e n).eval V) atTop (𝓝 S') := by
  rw [aux_sym_38, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨x, hx, h⟩
    choose e he using hx
    obtain rfl : x = fun n => ((e n).eval U, (e n).eval V) := funext fun n => (he n).symm
    exact ⟨e, h.fst_nhds, h.snd_nhds⟩
  · rintro ⟨e, h, h'⟩
    exact ⟨_, fun n => ⟨e n, rfl⟩, h.prodMk_nhds h'⟩

theorem aux_mem_lem_1539 (h : (S, S') ∈ aux_sym_38 U V ι) (h' : (B, B') ∈ aux_sym_38 U V κ) :
    (S.aux_sym_6126 B, S'.aux_sym_6126 B') ∈ aux_sym_38 U V (ι ⊕ κ) := by
  obtain ⟨e, h₁, h₂⟩ := tendsto_nhds_iff_lem.1 h
  obtain ⟨e', h₁', h₂'⟩ := tendsto_nhds_iff_lem.1 h'
  exact tendsto_nhds_iff_lem.2 ⟨fun n => (e n).aux_sym_6126 (e' n), aux_sym_3498.tendsto_nhds_lem_159 h₁ h₁', aux_sym_3498.tendsto_nhds_lem_159 h₂ h₂'⟩

theorem mem_of_matrix_lem_4 {t : Matrix κ ι R} (ht : AuxNs3403 t) (h : (S, S') ∈ aux_sym_38 U V ι) :
    (S.map t, S'.map t) ∈ aux_sym_38 U V κ := by
  obtain ⟨e, h₁, h₂⟩ := tendsto_nhds_iff_lem.1 h
  exact tendsto_nhds_iff_lem.2 ⟨fun n => (e n).map t ht, aux_sym_3498.tendsto_nhds_of_matrix_lem t h₁, aux_sym_3498.tendsto_nhds_of_matrix_lem t h₂⟩

theorem mem_of_matrix_lem_16 (t : Matrix κ ι R) (h : (S, S') ∈ aux_sym_38 U V ι) (h' : (B, B') ∈ aux_sym_38 U V κ) :
    (S ⊓ B.aux_sym_254 t, S' ⊓ B'.aux_sym_254 t) ∈ aux_sym_38 U V ι := by
  obtain ⟨e, h₁, h₂⟩ := tendsto_nhds_iff_lem.1 h
  obtain ⟨e', h₁', h₂'⟩ := tendsto_nhds_iff_lem.1 h'
  exact tendsto_nhds_iff_lem.2 ⟨fun n => .aux_sym_7234 t (e n) (e' n),
    aux_sym_3498.tendsto_nhds_lem_5 h₁ (aux_sym_3498.tendsto_nhds_of_matrix_lem_2 t h₁'), aux_sym_3498.tendsto_nhds_lem_5 h₂ (aux_sym_3498.tendsto_nhds_of_matrix_lem_2 t h₂')⟩

theorem mem_of_matrix_lem_11 (t : Matrix κ ι R) (h : (S, S') ∈ aux_sym_38 U V ι) (h' : (B, B') ∈ aux_sym_38 U V κ) :
    (S.map t ⊔ B, S'.map t ⊔ B') ∈ aux_sym_38 U V κ := by
  classical
  simpa only [matrix_eq_lem_72, Sub.aux_lem_78] using mem_of_matrix_lem_4 (matrix_lem_91 t) (aux_mem_lem_1539 h h')

theorem mem_of_matrix_lem_41 [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (aux_sym_1270 : t * s = 1)
    (h : (S, S') ∈ aux_sym_38 U V ι) : (S.aux_sym_254 s, S'.aux_sym_254 s) ∈ aux_sym_38 U V κ := by
  have hle : ∀ X : M.toAuxStruct26.Sub ι, X.map t ⊓ X.aux_sym_254 s = X.aux_sym_254 s := fun X => inf_eq_right.2 <| by
    rw [← Sub.aux_lem_78 (X.aux_sym_254 s), ← aux_sym_1270, ← Sub.aux_eq_lem_195]
    exact aux_lem_91 t (le_of_matrix_lem_3 s X)
  simpa only [hle] using mem_of_matrix_lem_16 s (mem_of_matrix_lem_4 (matrix_iff_lem_13.2 ⟨s, aux_sym_1270⟩) h) h

theorem aux_mem_lem_1950 (h : (S, S') ∈ aux_sym_38 U V ι) (h' : (T, T') ∈ aux_sym_38 U V ι) :
    (S ⊔ T, S' ⊔ T') ∈ aux_sym_38 U V ι := by
  classical
  simpa only [Sub.aux_lem_78] using mem_of_matrix_lem_11 1 h h'

theorem aux_mem_lem_2120 (h : (S, S') ∈ aux_sym_38 U V ι) (h' : (T, T') ∈ aux_sym_38 U V ι) :
    (S ⊓ T, S' ⊓ T') ∈ aux_sym_38 U V ι := by
  classical
  simpa only [Sub.aux_lem_27450] using mem_of_matrix_lem_16 1 h h'

theorem aux_le_lem_3819 (hUV : ∀ a, U a ≤ V a) (h : (S, S') ∈ aux_sym_38 U V ι) : S ≤ S' :=
  closure_minimal (by rintro _ ⟨e, rfl⟩; exact e.aux_sym_1237 hUV) aux_sym_3498.aux_sym_320 h

theorem aux_iff_lem_2051 : S ∈ aux_decl_224 U ι ↔ ∃ e : ℕ → aux_sym_8988 R A ι, Tendsto (fun n => (e n).eval U) atTop (𝓝 S) := by
  simp only [aux_decl_224, Set.mem_ofPred_eq, tendsto_nhds_iff_lem, and_self]

theorem aux_lem_8976 : IsClosed (aux_decl_224 U ι) := isClosed_closure.preimage (continuous_id.prodMk continuous_id)

theorem aux_mem_lem_1562 {f : A → A} (h : (S, S') ∈ aux_sym_38 V (U ∘ f) ι) : S' ∈ aux_decl_224 U ι :=
  let ⟨e, _, h₂⟩ := tendsto_nhds_iff_lem.1 h
  aux_iff_lem_2051.2 ⟨fun n => (e n).auxDef_3046 f, by simpa only [eval_eq_lem_83] using h₂⟩

theorem eval_lt_of_ennreal_nnreal_lem (h : S ∈ aux_decl_224 U ι) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ e : aux_sym_8988 R A ι, edist S (e.eval U) < ε := by
  obtain ⟨e, he⟩ := aux_iff_lem_2051.1 h
  obtain ⟨n, hn⟩ := (EMetric.tendsto_nhds.1 he ε hε).exists
  exact ⟨e n, by rwa [edist_comm]⟩

namespace AuxNs2406

theorem aux_lem_343 (hI : AuxNs2406 U V) (h : (S, S') ∈ aux_sym_38 U V ι) (h' : (T, T') ∈ aux_sym_38 U V ι) :
    M.rel S' T' = M.rel S T := by
  obtain ⟨e, h₁, h₂⟩ := tendsto_nhds_iff_lem.1 h
  obtain ⟨e', h₁', h₂'⟩ := tendsto_nhds_iff_lem.1 h'
  exact tendsto_nhds_unique (aux_sym_3498.tendsto_nhds_lem_214 h₂ h₂')
    ((aux_sym_3498.tendsto_nhds_lem_214 h₁ h₁').congr fun n => (hI ι _ _).symm)

theorem aux_eq_lem_194 (hI : AuxNs2406 U V) (h : (S, S') ∈ aux_sym_38 U V ι) (h' : (T, T') ∈ aux_sym_38 U V ι) :
    edist S' T' = edist S T := by
  rw [aux_sym_3498.aux_eq_lem_3077, aux_sym_3498.aux_eq_lem_3077, hI.aux_lem_343 h h', hI.aux_lem_343 h' h]

theorem aux_sym_85 (hI : AuxNs2406 U V) (h : (S, S') ∈ aux_sym_38 U V ι) (h' : (T, T') ∈ aux_sym_38 U V ι) : S' ≤ T' ↔ S ≤ T :=
  ⟨fun hle => M.strict (hI.aux_lem_343 h h' ▸ M.aux_sym_7315 hle), fun hle => M.strict (hI.aux_lem_343 h h' ▸ M.aux_sym_7315 hle)⟩

theorem aux_lem_392 (hI : AuxNs2406 U V) (h : (S, S') ∈ aux_sym_38 U V ι) (h' : (S, T') ∈ aux_sym_38 U V ι) : S' = T' :=
  le_antisymm ((hI.aux_sym_85 h h').2 le_rfl) ((hI.aux_sym_85 h' h).2 le_rfl)

theorem aux_mem_lem_2107 (hI : AuxNs2406 U V) (h : S ∈ aux_decl_224 U ι) : ∃ S', (S, S') ∈ aux_sym_38 U V ι := by
  obtain ⟨e, he⟩ := aux_iff_lem_2051.1 h
  have hc : CauchySeq fun n => (e n).eval V := by
    simpa only [EMetric.cauchySeq_iff, hI.aux_eq_lem_194 (eval_mem_lem_2 _) (eval_mem_lem_2 _)] using he.cauchySeq
  obtain ⟨S', hS'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨S', tendsto_nhds_iff_lem.2 ⟨e, he, hS'⟩⟩

theorem aux_mem_lem_501 (hI : AuxNs2406 U V) {f : A → A} {S'' : M.toAuxStruct26.Sub ι} (h : (S, S') ∈ aux_sym_38 U (U ∘ f) ι)
    (h' : (S', S'') ∈ aux_sym_38 U V ι) : (S, S'') ∈ aux_sym_38 U (V ∘ f) ι := by
  obtain ⟨e, h₁, h₂⟩ := tendsto_nhds_iff_lem.1 h
  refine tendsto_nhds_iff_lem.2 ⟨e, h₁, ?_⟩
  simp only [← eval_eq_lem_83] at h₂ ⊢
  simpa only [EMetric.tendsto_nhds, hI.aux_eq_lem_194 (eval_mem_lem_2 _) h'] using h₂
end AuxNs2406
end aux_sym_8988

end aux_sym_4249
