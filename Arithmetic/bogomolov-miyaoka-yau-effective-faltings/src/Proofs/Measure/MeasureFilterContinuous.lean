import Proofs.Measure.MeasureIntermediateFieldMvpoly8
import Proofs.MvPolynomial.MvpolyEval5
import Proofs.Submodule.FinrankSubmoduleLinearMapEq5
import Proofs.Measure.MeasureSubmoduleLinearMap9

noncomputable section

open MeasureTheory Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.Core
open MvpolyEvalNs2 FinrankSubmoduleNs4 MeasureSubmoduleNs

theorem aux_lem_16251 : AuxNs5598 := by
  intro _ _ hL n i X _ A U z hU hz
  obtain ⟨a, rfl⟩ := Quotient.mk''_surjective z
  choose e he using fun j (g : A.G) => (hL X A j).2.2.2.2.1 g
  have h_step_23906 : ∀ j g y, A.proj j (e j g y) = A.proj j y := by
    intro j g y
    induction y using Quotient.inductionOn' with
    | h b => rw [he]; exact A.principal.inv g b
  have h_step_18646 : ∀ j (h : i ≤ j) g y, A.aux_sym_302 h (e j g y) = e i g (A.aux_sym_302 h y) := by
    intro j h g y
    induction y using Quotient.inductionOn' with
    | h b => rw [he]; exact (he i g b).symm
  have h_step_3420 : IsCoveringMap (A.proj i) := (hL X A i).2.2.1
  set z : A.AuxNs345 i := Quotient.mk'' a with h_step_16160
  set S := A.proj i ⁻¹' U.Ω with hS
  set F := A.proj i ⁻¹' {A.proj i z} with hF
  have h_step_9216 : F.encard = (A.N i).index := ((hL X A i).2.1 (n + 1) U).2 _ hz
  have h_step_30989 : F.Finite := Set.finite_of_encard_eq_coe h_step_9216
  set 𝒞 := (fun y => connectedComponentIn S y) '' F with h𝒞
  let _ : Fintype 𝒞 := (h_step_30989.image _).fintype
  have hG : ∀ y ∈ F, ∃ g, e i g z = y := by
    intro y hy
    obtain ⟨b, rfl⟩ := Quotient.mk''_surjective y
    obtain ⟨g, hg, -⟩ := A.principal.trans a b (mem_univ _) hy
    exact ⟨g, by rw [h_step_16160, he, hg]⟩
  have hK : ∀ k : 𝒞, ∃ g, connectedComponentIn S (e i g z) = k.1 := by
    rintro ⟨_, y, hy, rfl⟩
    obtain ⟨g, hg⟩ := hG y hy
    exact ⟨g, by rw [hg]⟩
  choose g hg using hK
  have h_step_41095 : ∀ (k : 𝒞) y, e i (g k) y ∈ S ↔ y ∈ S := fun k y => by
    simp only [hS, mem_preimage, h_step_23906]
  have h_step_5657 : ∀ k : 𝒞, e i (g k) '' connectedComponentIn S z = k.1 := fun k => by
    rw [aux_eq_lem_4297 S _ (h_step_41095 k), hg]
  have hpI : ∀ (k : 𝒞) y, (U.pull (A.proj i)).p (e i (g k) y) = (U.pull (A.proj i)).p y := by
    intro k y
    show U.p (A.proj i _) = U.p (A.proj i _)
    rw [h_step_23906]
  have h0 : connectedComponentIn S z ⊆ S := connectedComponentIn_subset S z
  have aux_sym_446 : IsClopen ((↑) ⁻¹' connectedComponentIn S z : Set S) :=
    aux_lem_1782 hU.1 h_step_3420 z
  have h_step_14511 : ∀ (k k' : 𝒞) y y', y ∈ connectedComponentIn S z → y' ∈ connectedComponentIn S z →
      e i (g k) y = e i (g k') y' → k = k' := by
    intro k k' y y' hy hy' h_step_17688
    have h1 : e i (g k) y ∈ k.1 := h_step_5657 k ▸ mem_image_of_mem _ hy
    have h2 : e i (g k) y ∈ k'.1 := by rw [h_step_17688, ← h_step_5657 k']; exact mem_image_of_mem _ hy'
    have c1 : k.1 = connectedComponentIn S (e i (g k) y) := by
      rw [← hg k] at h1 ⊢; exact connectedComponentIn_eq h1
    have c2 : k'.1 = connectedComponentIn S (e i (g k) y) := by
      rw [← hg k'] at h2 ⊢; exact connectedComponentIn_eq h2
    exact Subtype.ext (c1.trans c2.symm)
  have h_step_24801 : ∀ w ∈ S, ∃ k : 𝒞, ∃ y₀ ∈ connectedComponentIn S z, e i (g k) y₀ = w := by
    intro w hw
    obtain ⟨y, hy, hyw⟩ := aux_eq_lem_16534 hU h_step_3420 hw hz
    have aux_sym_8175 : y ∈ F := hy
    refine ⟨⟨_, mem_image_of_mem _ aux_sym_8175⟩, ?_⟩
    have hw' : w ∈ e i (g ⟨_, mem_image_of_mem _ aux_sym_8175⟩) '' connectedComponentIn S z := by
      rw [h_step_5657]
      show w ∈ connectedComponentIn S y
      rw [← connectedComponentIn_eq hyw]
      exact mem_connectedComponentIn hw
    obtain ⟨y₀, hy₀, h⟩ := hw'
    exact ⟨y₀, hy₀, h⟩
  refine ⟨Fintype.card 𝒞, ?_, fun φ _ => ⟨?_, fun j h => ?_⟩⟩
  · rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    calc 𝒞.ncard ≤ F.ncard := Set.ncard_image_le h_step_30989
      _ = (A.N i).index := by rw [Set.ncard_def, h_step_9216]; rfl
  · have hinv : ∀ (s ε : ℝ) (k : 𝒞) y, (s • (φ ∘ A.proj i + ε • (U.pull (A.proj i)).α)) (e i (g k) y) =
        (s • (φ ∘ A.proj i + ε • (U.pull (A.proj i)).α)) y := by
      intro s ε k y
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Function.comp_apply, aux_sym_2191.α, hpI, h_step_23906]
    have aux_sym_6589 := aux_eq_lem_7324 (U.pull (A.proj i)) ((U.pull (A.proj i)).comp z) (Fintype.card 𝒞)
      (φ ∘ A.proj i) fun s ε => (card_eq_lem_185 (U.pull (A.proj i)) (connectedComponentIn S z)
        (fun k => e i (g k)) hpI h_step_41095 h0 aux_sym_446 h_step_14511 h_step_24801 _ (hinv s ε)).2
    exact aux_sym_6589.symm.le
  · have hcomp : A.proj i ∘ A.aux_sym_302 h = A.proj j := ((hL X A j).2.2.2.2.2 i h).1
    have h_step_1692 : Continuous (A.aux_sym_302 h) := ((hL X A j).2.2.2.2.2 i h).2.1.continuous
    have hreg : ((U.pull (A.proj i)).comp z).pull (A.aux_sym_302 h) =
        aux_sym_2191.mk (A.aux_sym_302 h ⁻¹' connectedComponentIn S z) (U.pull (A.proj j)).p U.Δ := by
      show aux_sym_2191.mk _ ((U.p ∘ A.proj i) ∘ A.aux_sym_302 h) U.Δ = aux_sym_2191.mk _ (U.p ∘ A.proj j) U.Δ
      rw [← hcomp]; rfl
    have h_step_53116 : ∀ (k : 𝒞) y, (U.pull (A.proj j)).p (e j (g k) y) = (U.pull (A.proj j)).p y := by
      intro k y
      show U.p (A.proj j _) = U.p (A.proj j _)
      rw [h_step_23906]
    have h_step_30489 : ∀ (k : 𝒞) y, e j (g k) y ∈ (U.pull (A.proj j)).Ω ↔ y ∈ (U.pull (A.proj j)).Ω := by
      intro k y
      show A.proj j _ ∈ U.Ω ↔ A.proj j _ ∈ U.Ω
      rw [h_step_23906]
    have h_step_52854 : A.aux_sym_302 h ⁻¹' connectedComponentIn S z ⊆ (U.pull (A.proj j)).Ω := by
      intro y hy
      show A.proj j y ∈ U.Ω
      rw [← hcomp]; exact h0 hy
    have h_step_19031 : IsClopen ((↑) ⁻¹' (A.aux_sym_302 h ⁻¹' connectedComponentIn S z) : Set (U.pull (A.proj j)).Ω) :=
      have h_step_52093 : ∀ y : (U.pull (A.proj j)).Ω, A.aux_sym_302 h y.1 ∈ S := fun y => by
        show A.proj i (A.aux_sym_302 h y) ∈ U.Ω
        rw [← Function.comp_apply (f := A.proj i), hcomp]; exact y.2
      aux_sym_446.preimage (f := fun y : (U.pull (A.proj j)).Ω => (⟨A.aux_sym_302 h y, h_step_52093 y⟩ : S))
        (Continuous.subtype_mk (h_step_1692.comp continuous_subtype_val) h_step_52093)
    have h_step_22938 : ∀ (k k' : 𝒞) y y', y ∈ A.aux_sym_302 h ⁻¹' connectedComponentIn S z →
        y' ∈ A.aux_sym_302 h ⁻¹' connectedComponentIn S z → e j (g k) y = e j (g k') y' → k = k' := by
      intro k k' y y' hy hy' h_step_17688
      refine h_step_14511 k k' _ _ hy hy' ?_
      rw [← h_step_18646, ← h_step_18646, h_step_17688]
    have h_step_52639 : ∀ y ∈ (U.pull (A.proj j)).Ω, ∃ k : 𝒞, ∃ y₀ ∈ A.aux_sym_302 h ⁻¹' connectedComponentIn S z,
        e j (g k) y₀ = y := by
      intro y hy
      have hyS : A.aux_sym_302 h y ∈ S := by
        show A.proj i (A.aux_sym_302 h y) ∈ U.Ω
        rw [← Function.comp_apply (f := A.proj i), hcomp]; exact hy
      obtain ⟨k, y₀, hy₀, hk⟩ := h_step_24801 _ hyS
      refine ⟨k, (e j (g k)).symm y, ?_, by simp⟩
      have : e i (g k) (A.aux_sym_302 h ((e j (g k)).symm y)) = e i (g k) y₀ := by
        rw [← h_step_18646, Homeomorph.apply_symm_apply, hk]
      show A.aux_sym_302 h ((e j (g k)).symm y) ∈ connectedComponentIn S z
      rw [(e i (g k)).injective this]; exact hy₀
    have := (card_eq_lem_185 (U.pull (A.proj j)) (A.aux_sym_302 h ⁻¹' connectedComponentIn S z)
      (fun k => e j (g k)) h_step_53116 h_step_30489 h_step_52854 h_step_19031 h_step_22938 h_step_52639 (φ ∘ A.proj j) fun k y => by
        simp only [Function.comp_apply, h_step_23906]).1
    rw [hreg, this]
    exact le_rfl

end aux_sym_5167.aux_sym_7962.Core
