module

public import Proofs.Matrix.MatrixTendstoNhdsLe9
public import Proofs.Measure.MeasureFilterEnnrealIff2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs2399
universe u

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_le_lem_3127 {M : AuxStruct318.{u} R} {A A' B B' : M.toAuxStruct26.Sub ι} (hA : M.rel A A' = 0)
    (hB : M.rel B' B = 0) :
    M.rel A B ≤ M.rel A' B' := by
  simpa [hA, hB] using (aux_le_lem_7259 M A A' B).trans (add_le_add le_rfl (aux_le_lem_7259 M A' B' B))

def congr (M : AuxStruct318.{u} R) : M.toAuxStruct26.aux_decl_141 where
  le A B := M.rel A B = 0
  of_le := fun h => M.aux_sym_7315 h
  trans {_ _ A B C} h h' := nonpos_iff_eq_zero.1
    ((aux_le_lem_3127 (A := A) (A' := B) (B := C) h (M.aux_sym_7315 le_rfl)).trans_eq h')
  inf C h := nonpos_iff_eq_zero.1 ((aux_le_lem_8682 M _ _ C).trans_eq h)
  sup C h := nonpos_iff_eq_zero.1 ((aux_le_lem_7067 M _ _ C).trans_eq h)
  map t _ _ h := nonpos_iff_eq_zero.1 ((aux_le_lem_1306 M t _ _).trans_eq h)
  comap t _ _ h := nonpos_iff_eq_zero.1 ((le_of_matrix_lem_122 M t _ _).trans_eq h)

theorem of_ennreal_nnreal_lem {M : AuxStruct318.{u} R} {N : AuxStruct26.{u} R} (φ : M.toAuxStruct26.Hom N)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    {r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞}
    (hr : ∀ ι [Fintype ι] A B, r (φ.app ι A) (φ.app ι B) = M.rel A B) : MatrixEnnrealNnrealStruct N r := by
  constructor
  · intro ι _ X Y hXY
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
    rw [← inf_eq_left.2 hXY, ← InfHomClass.map_inf, hr]
    exact M.aux_sym_7315 inf_le_right
  · intro ι _ X Y
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
    rw [← InfHomClass.map_inf, hr, hr, M.fld_2898]
  · intro ι _ X Y Z h_step_36932 hYX
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, d, rfl⟩ := And.intro (hs ι X) (And.intro (hs ι Y) (hs ι Z))
    rw [← inf_eq_left.2 hYX, ← inf_eq_left.2 (le_inf h_step_36932 (h_step_36932.trans hYX))]
    rw [← InfHomClass.map_inf, ← InfHomClass.map_inf, hr, hr, hr]
    exact M.rel_add inf_le_right inf_le_right
  · intro ι κ _ _ t X Y
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs κ Y)
    rw [← AuxStruct26.Hom.aux_sym_2216, ← SupHomClass.map_sup, ← AuxStruct26.Hom.matrix_fld_24, hr, hr, M.rel_map]

private theorem aux_eq_lem_13503 {α β F : Type*} [Lattice α] [Lattice β] [FunLike F α β]
    [SupHomClass F α β] {f : F} (hf : Function.Surjective f) {A : ℕ → β} (hA : Monotone A) :
    ∃ a : ℕ → α, Monotone a ∧ ∀ n, f (a n) = A n :=
  ⟨partialSups (Function.surjInv hf ∘ A), (partialSups _).monotone, fun n => by
    rw [← map_partialSups]; simpa [Function.surjInv_eq] using congrFun hA.partialSups_eq n⟩

theorem aux_lem_5406 {M N : AuxStruct318.{u} R} (hM : M.AuxNs416) (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hr : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : N.AuxNs416 := by
  constructor
  · intro ι _ A hA hb
    obtain ⟨a, ha, h_step_43564⟩ := aux_eq_lem_13503 (hs ι) hA
    obtain rfl := funext h_step_43564
    obtain ⟨B, h₁, h₂⟩ := hM.up a ha (by simpa only [hr] using hb)
    exact ⟨φ.app ι B, fun n => by simpa only [hr] using h₁ n, by simpa only [hr] using h₂⟩
  · intro ι _ A hA hb
    obtain ⟨a, ha, h_step_43564⟩ := aux_eq_lem_13503 (α := (M.toAuxStruct26.Sub ι)ᵒᵈ)
      (β := (N.toAuxStruct26.Sub ι)ᵒᵈ) (f := InfHom.dual ⟨φ.app ι, map_inf _⟩) (hs ι ·) hA.dual_right
    obtain rfl : A = fun n => φ.app ι (OrderDual.ofDual (a n)) := funext fun n => (h_step_43564 n).symm
    obtain ⟨B, h₁, h₂⟩ := hM.down (fun n => OrderDual.ofDual (a n)) ha (by simpa only [hr] using hb)
    exact ⟨φ.app ι B, fun n => by simpa only [hr] using h₁ n, by simpa only [hr] using h₂⟩

theorem aux_lem_6750 (M : AuxStruct318.{u} R) (h : M.AuxNs416) :
    ∃ (N : AuxStruct328.{u} R) (φ : M.toAuxStruct26.Hom N.toAuxStruct26),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toAuxStruct26.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hs, hφ⟩ := AuxStruct26.aux_iff_lem_1156 M.toAuxStruct26 (AuxNs2399.congr M)
  have key : ∀ {ι} [Fintype ι] {X Y : M.toAuxStruct26.Sub ι}, φ.app ι X = φ.app ι Y → M.rel X Y = 0 :=
    fun e => (hφ _ _ _).1 e.le
  let r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞ := fun X Y =>
    M.rel (Function.surjInv (hs _) X) (Function.surjInv (hs _) Y)
  have hr (ι) [Fintype ι] (A B : M.toAuxStruct26.Sub ι) : r (φ.app ι A) (φ.app ι B) = M.rel A B := by
    have e := Function.surjInv_eq (hs ι)
    exact le_antisymm (aux_le_lem_3127 (key (e _)) (key (e _).symm))
      (aux_le_lem_3127 (key (e _).symm) (key (e _)))
  let P : AuxStruct318.{u} R := AuxStruct318.aux_decl_157 N r (of_ennreal_nnreal_lem φ hs hr)
  refine ⟨{ toAuxStruct318 := P, strict := ?_, complete := aux_lem_5406 (N := P) h φ hs hr },
    φ, hs, hr⟩
  intro ι _ X Y hXY
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
  exact (hφ ι a b).2 ((hr ι a b).symm.trans hXY)

section Extend
variable {M : AuxStruct26.{u} R} {N : AuxStruct318.{u} R} {P : AuxStruct328.{u} R} {φ : M.Hom N.toAuxStruct26} {ψ : M.Hom P.toAuxStruct26}
  {c : ℝ≥0}

theorem tendsto_nhds_exists_lem_8 (hφ : ∀ B : N.toAuxStruct26.Sub ι, ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (B : N.toAuxStruct26.Sub ι) :
    ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) := by
  choose A hA using fun n : ℕ => hφ B (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  exact ⟨A, tendsto_iff_edist_tendsto_0.2 <|
    tendsto_nhds_bot_mono' ENNReal.tendsto_inv_nat_nhds_zero fun n => (hA n).le⟩

theorem tendsto_nhds_of_filter_lem {α : Type*} {l : Filter α} {a : α → ℝ≥0∞} {b : ℝ≥0∞} (c : ℝ≥0)
    (h : Tendsto a l (𝓝 b)) :
    Tendsto (fun x => c * a x) l (𝓝 (c * b)) :=
  ENNReal.Tendsto.const_mul h (Or.inr ENNReal.coe_ne_top)

private theorem aux_eq_lem_9359
    (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    (A B : M.Sub ι) : edist (ψ.app ι A) (ψ.app ι B) = c * edist (φ.app ι A) (φ.app ι B) := by
  rw [aux_eq_lem_3077, aux_eq_lem_3077, h, h, mul_add]

theorem tendsto_nhds_exists_lem_5
    (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    {B : N.toAuxStruct26.Sub ι} (hB : ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B)) :
    ∃ C : P.toAuxStruct26.Sub ι, ∀ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) →
      Tendsto (fun n => ψ.app ι (A n)) atTop (𝓝 C) := by
  obtain ⟨A₀, hA₀⟩ := hB
  obtain ⟨b, hb, hb₀⟩ := EMetric.cauchySeq_iff_le_tendsto_0.1 hA₀.cauchySeq
  have hc : CauchySeq fun n => ψ.app ι (A₀ n) := EMetric.cauchySeq_iff_le_tendsto_0.2
    ⟨fun k => (c : ℝ≥0∞) * b k, fun n m k hn hm =>
      (aux_eq_lem_9359 h _ _).trans_le (mul_le_mul_right (hb n m k hn hm) _),
      by simpa using AuxNs2399.tendsto_nhds_of_filter_lem c hb₀⟩
  obtain ⟨C, hC⟩ := aux_lem_21994 P.complete hc
  refine ⟨C, fun A hA => ?_⟩
  have h₁ := (AuxNs2399.tendsto_nhds_of_filter_lem c (hA.edist hA₀)).add (tendsto_iff_edist_tendsto_0.1 hC)
  rw [edist_self, mul_zero, zero_add] at h₁
  refine tendsto_iff_edist_tendsto_0.2 (tendsto_nhds_bot_mono' h₁ fun n => ?_)
  rw [← aux_eq_lem_9359 h]
  exact edist_triangle _ _ _

theorem aux_lem_131
    (hφ : ∀ ι [Fintype ι] (B : N.toAuxStruct26.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toAuxStruct26.Hom P.toAuxStruct26, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  choose a ha using fun ι [Fintype ι] (B : N.toAuxStruct26.Sub ι) => tendsto_nhds_exists_lem_8 (hφ ι) B
  choose F hF using fun ι [Fintype ι] (B : N.toAuxStruct26.Sub ι) => tendsto_nhds_exists_lem_5 (h ι) ⟨_, ha ι B⟩
  have aux_sym_9298 (ι) [Fintype ι] (A : M.Sub ι) : F ι (φ.app ι A) = ψ.app ι A :=
    eq_of_tendsto_nhds_lem_3 (hF ι _ (fun _ => A) tendsto_const_nhds) tendsto_const_nhds
  let χ : N.toAuxStruct26.Hom P.toAuxStruct26 :=
    { app := fun ι _ =>
        { toFun := F ι
          map_sup' := fun X Y => eq_of_tendsto_nhds_lem_3 (hF ι _ (fun n => a ι X n ⊔ a ι Y n)
            (by simpa only [SupHomClass.map_sup] using tendsto_nhds_lem_2 (ha ι X) (ha ι Y)))
            (by simpa only [SupHomClass.map_sup] using
              tendsto_nhds_lem_2 (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y)))
          map_inf' := fun X Y => eq_of_tendsto_nhds_lem_3 (hF ι _ (fun n => a ι X n ⊓ a ι Y n)
            (by simpa only [InfHomClass.map_inf] using tendsto_nhds_lem_5 (ha ι X) (ha ι Y)))
            (by simpa only [InfHomClass.map_inf] using
              tendsto_nhds_lem_5 (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y)))
          map_top' := by simpa using aux_sym_9298 ι ⊤
          map_bot' := by simpa using aux_sym_9298 ι ⊥ }
      aux_sym_2216 := fun t X => eq_of_tendsto_nhds_lem_3 (hF _ _ (fun n => (a _ X n).map t)
        (by simpa only [AuxStruct26.Hom.aux_sym_2216] using tendsto_nhds_of_matrix_lem t (ha _ X)))
        (by simp only [AuxStruct26.Hom.aux_sym_2216]; exact tendsto_nhds_of_matrix_lem t (hF _ _ _ (ha _ X)))
      matrix_fld_24 := fun t Y => eq_of_tendsto_nhds_lem_3 (hF _ _ (fun n => (a _ Y n).aux_sym_254 t)
        (by simpa only [AuxStruct26.Hom.matrix_fld_24] using tendsto_nhds_of_matrix_lem_2 t (ha _ Y)))
        (by simp only [AuxStruct26.Hom.matrix_fld_24]; exact tendsto_nhds_of_matrix_lem_2 t (hF _ _ _ (ha _ Y))) }
  refine ⟨χ, ⟨aux_sym_9298, fun ι _ X Y => tendsto_nhds_unique
    (tendsto_nhds_lem_214 (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y))) ?_⟩, ?_⟩
  · simpa only [h] using AuxNs2399.tendsto_nhds_of_filter_lem c (tendsto_nhds_lem_214 (ha ι X) (ha ι Y))
  rintro χ' ⟨hχ, h_step_40132⟩
  refine AuxStruct26.Hom.ext fun ι _ X => eq_of_tendsto_nhds_lem_3 ?_ (hF ι _ _ (ha ι X))
  have hL : LipschitzWith c (χ'.app ι) := fun A B => by rw [aux_eq_lem_3077, aux_eq_lem_3077, h_step_40132, h_step_40132, mul_add]
  simpa only [Function.comp_def, hχ] using (hL.continuous.tendsto X).comp (ha ι X)
end Extend

end aux_sym_4249.AuxNs2399
