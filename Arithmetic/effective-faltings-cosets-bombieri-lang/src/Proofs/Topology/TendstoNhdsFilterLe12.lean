module

public import Proofs.Matrix.MatrixTendstoNhdsLe5
public import Proofs.Measure.MeasureFilterEnnrealIff

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs2399
universe u

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

def congr (M : AuxStruct318.{u} R) : M.toAuxStruct26.aux_decl_141 where
  le A B := M.rel A B = 0
  of_le := M.aux_sym_7315
  trans {_ _ A B C} h h' := le_zero_iff.1 ((aux_le_lem_7259 M A B C).trans (by rw [h, h', add_zero]))
  inf C h := le_zero_iff.1 ((aux_le_lem_8682 M _ _ C).trans h.le)
  sup C h := le_zero_iff.1 ((aux_le_lem_7067 M _ _ C).trans h.le)
  map t _ _ h := le_zero_iff.1 ((aux_le_lem_1306 M t _ _).trans h.le)
  comap t _ _ h := le_zero_iff.1 ((le_of_matrix_lem_122 M t _ _).trans h.le)

theorem aux_le_lem_3127 {M : AuxStruct318.{u} R} {A A' B B' : M.toAuxStruct26.Sub ι} (hA : M.rel A A' = 0) (hB : M.rel B' B = 0) :
    M.rel A B ≤ M.rel A' B' := by
  simpa [hA, hB] using (aux_le_lem_7259 M A A' B).trans (add_le_add le_rfl (aux_le_lem_7259 M A' B' B))

theorem of_ennreal_nnreal_lem {M : AuxStruct318.{u} R} {N : AuxStruct26.{u} R} (φ : M.toAuxStruct26.Hom N)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    {r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞}
    (hr : ∀ ι [Fintype ι] A B, r (φ.app ι A) (φ.app ι B) = M.rel A B) : MatrixEnnrealNnrealStruct N r where
  aux_sym_7315 {ι _ X Y} h := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← inf_eq_left.2 h, ← φ.aux_eq_lem_2067, hr, M.aux_sym_7315 inf_le_right]
  fld_2898 {ι _} X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← φ.aux_eq_lem_2067, hr, hr, M.fld_2898]
  rel_add {ι _ X Y Z} h h' := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    obtain ⟨C, rfl⟩ := hs ι Z
    rw [← inf_eq_right.2 h, ← inf_eq_right.2 h', ← φ.aux_eq_lem_2067, ← φ.aux_eq_lem_2067, hr, hr, hr,
      M.rel_add inf_le_left inf_le_left]
  rel_map {ι κ _ _} t X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs κ Y
    rw [← φ.aux_sym_2216, ← φ.aux_sym_1511, ← φ.matrix_fld_24, hr, hr, M.rel_map]

theorem aux_lem_5406 {M N : AuxStruct318.{u} R} (hM : M.AuxNs416) (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hr : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : N.AuxNs416 :=
  of_tendsto_nhds_lem_20 fun ι _ X hX => by
    choose A hA using fun n => hs ι (X n)
    obtain ⟨B, hB⟩ := aux_lem_21994 hM (A := A) (by simpa only [aux_iff_lem_24, ← hA, hr] using hX)
    exact ⟨φ.app ι B, by simpa only [tendsto_nhds_iff_of_filter_lem, ← hA, hr] using hB⟩

theorem aux_lem_6750 (M : AuxStruct318.{u} R) (h : M.AuxNs416) : ∃ (N : AuxStruct328.{u} R) (φ : M.toAuxStruct26.Hom N.toAuxStruct26),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toAuxStruct26.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hs, hle⟩ := M.toAuxStruct26.aux_iff_lem_1156 (congr M)
  choose σ hσ using hs
  have hr : ∀ ι [Fintype ι] (A B : M.toAuxStruct26.Sub ι), M.rel (σ ι (φ.app ι A)) (σ ι (φ.app ι B)) = M.rel A B :=
    fun ι _ A B => le_antisymm (aux_le_lem_3127 ((hle ι _ _).1 (hσ ι _).le) ((hle ι _ _).1 (hσ ι _).ge))
      (aux_le_lem_3127 ((hle ι _ _).1 (hσ ι _).ge) ((hle ι _ _).1 (hσ ι _).le))
  have hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι) := fun ι _ X => ⟨_, hσ ι X⟩
  let P : AuxStruct318.{u} R := .aux_decl_157 N (fun {ι} _ X Y => M.rel (σ ι X) (σ ι Y)) (of_ennreal_nnreal_lem φ hs hr)
  refine ⟨⟨P, fun {ι _ X Y} h₀ => ?_, aux_lem_5406 (N := P) h φ hs hr⟩, φ, hs, hr⟩
  rw [← hσ ι X, ← hσ ι Y]
  exact (hle ι _ _).2 h₀

section Extend
variable {M : AuxStruct26.{u} R} {N : AuxStruct318.{u} R} {P : AuxStruct328.{u} R} {φ : M.Hom N.toAuxStruct26} {ψ : M.Hom P.toAuxStruct26} {c : ℝ≥0}

theorem tendsto_nhds_exists_lem_8 (hφ : ∀ B : N.toAuxStruct26.Sub ι, ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) (B : N.toAuxStruct26.Sub ι) :
    ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) := by
  have h : B ∈ closure (Set.range (φ.app ι)) := EMetric.mem_closure_iff.2 fun ε hε =>
    (hφ B ε hε).elim fun A hA => ⟨_, ⟨A, rfl⟩, by rwa [edist_comm]⟩
  obtain ⟨X, hX, lim⟩ := mem_closure_iff_seq_limit.1 h
  choose A hA using hX
  exact ⟨A, by simpa only [hA] using lim⟩

theorem tendsto_nhds_of_filter_lem {α : Type*} {l : Filter α} {a : α → ℝ≥0∞} {b : ℝ≥0∞} (c : ℝ≥0) (h : Tendsto a l (𝓝 b)) :
    Tendsto (fun x => c * a x) l (𝓝 (c * b)) := ENNReal.Tendsto.const_mul h (.inr ENNReal.coe_ne_top)

theorem tendsto_nhds_exists_lem_5 (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    {B : N.toAuxStruct26.Sub ι} (hB : ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B)) :
    ∃ C : P.toAuxStruct26.Sub ι, ∀ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) →
      Tendsto (fun n => ψ.app ι (A n)) atTop (𝓝 C) := by
  obtain ⟨A₀, h₀⟩ := hB
  have aux_sym_3169 : CauchySeq fun n => ψ.app ι (A₀ n) := aux_iff_lem_24.2 fun ε hε => by
    have lim := tendsto_nhds_of_filter_lem c (tendsto_nhds_lem_214 (h₀.comp tendsto_fst) (h₀.comp (tendsto_snd (f := atTop))))
    rw [aux_eq_zero_lem_1373, mul_zero, prod_atTop_atTop_eq] at lim
    obtain ⟨k, hk⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 lim ε hε)
    exact ⟨max k.1 k.2, fun m hm n hn => (h _ _).trans_le (hk (m, n) ⟨le_of_max_le_left hm, le_of_max_le_right hn⟩)⟩
  obtain ⟨C, hC⟩ := aux_lem_21994 P.complete aux_sym_3169
  refine ⟨C, fun A hA => tendsto_nhds_iff_of_filter_lem.2 ?_⟩
  have aux_sym_3679 : Tendsto (fun n => edist (ψ.app ι (A n)) (ψ.app ι (A₀ n))) atTop (𝓝 0) := by
    simpa only [edist_self, aux_eq_lem_3077, h, ← mul_add, aux_eq_zero_lem_1373, add_zero, mul_zero] using tendsto_nhds_of_filter_lem c (hA.edist h₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [aux_eq_lem_3077] using aux_sym_3679.add (tendsto_nhds_iff_of_filter_lem.1 hC)) (fun _ => zero_le)
    fun n => edist_triangle (ψ.app ι (A n)) (ψ.app ι (A₀ n)) C

theorem aux_lem_131 (hφ : ∀ ι [Fintype ι] (B : N.toAuxStruct26.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toAuxStruct26.Hom P.toAuxStruct26, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  have seq := fun ι [Fintype ι] => tendsto_nhds_exists_lem_8 (hφ ι)
  choose f hf using fun ι [Fintype ι] B => tendsto_nhds_exists_lem_5 (h ι) (seq ι B)
  have ext : ∀ ι [Fintype ι] A, f ι (φ.app ι A) = ψ.app ι A := fun ι _ A =>
    eq_of_tendsto_nhds_lem_3 (hf ι _ (fun _ => A) tendsto_const_nhds) tendsto_const_nhds
  let χ : N.toAuxStruct26.Hom P.toAuxStruct26 :=
    { app ι _ :=
        { toFun := f ι
          map_sup' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine eq_of_tendsto_nhds_lem_3 (hf ι _ (fun n => A n ⊔ B n) (by simpa using tendsto_nhds_lem_2 hA hB)) ?_
            simpa using tendsto_nhds_lem_2 (hf ι X A hA) (hf ι Y B hB)
          map_inf' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine eq_of_tendsto_nhds_lem_3 (hf ι _ (fun n => A n ⊓ B n) (by simpa using tendsto_nhds_lem_5 hA hB)) ?_
            simpa using tendsto_nhds_lem_5 (hf ι X A hA) (hf ι Y B hB)
          map_top' := by simpa using ext ι ⊤
          map_bot' := by simpa using ext ι ⊥ }
      aux_sym_2216 {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq ι X
        refine eq_of_tendsto_nhds_lem_3 (hf κ _ (fun n => (A n).map t) (by simpa only [φ.aux_sym_2216] using tendsto_nhds_of_matrix_lem t hA)) ?_
        simp only [ψ.aux_sym_2216]
        exact tendsto_nhds_of_matrix_lem t (hf ι X A hA)
      matrix_fld_24 {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq κ X
        refine eq_of_tendsto_nhds_lem_3 (hf ι _ (fun n => (A n).aux_sym_254 t)
          (by simpa only [φ.matrix_fld_24] using tendsto_nhds_of_matrix_lem_2 t hA)) ?_
        simp only [ψ.matrix_fld_24]
        exact tendsto_nhds_of_matrix_lem_2 t (hf κ X A hA) }
  refine ⟨χ, ⟨ext, fun ι _ X Y => ?_⟩, fun χ' ⟨ext', scale⟩ => AuxStruct26.Hom.ext fun ι _ X => ?_⟩
  · obtain ⟨A, hA⟩ := seq ι X
    obtain ⟨B, hB⟩ := seq ι Y
    refine tendsto_nhds_unique (tendsto_nhds_lem_214 (hf ι X A hA) (hf ι Y B hB)) ?_
    simpa only [h] using tendsto_nhds_of_filter_lem c (tendsto_nhds_lem_214 hA hB)
  · obtain ⟨A, hA⟩ := seq ι X
    refine eq_of_tendsto_nhds_lem_3 ?_ (hf ι X A hA)
    simpa only [tendsto_nhds_iff_of_filter_lem, ← ext', scale, ← mul_add, mul_zero] using tendsto_nhds_of_filter_lem c (tendsto_nhds_iff_of_filter_lem.1 hA)
end Extend

end aux_sym_4249.AuxNs2399
