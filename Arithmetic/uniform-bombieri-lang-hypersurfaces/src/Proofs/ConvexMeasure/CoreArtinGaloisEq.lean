import Proofs.PolynomialRings.MilnorWoodComp
import Proofs.PolynomialRings.PolynomialRingsNs1362PolynomialRings728
import Proofs.MatrixLinear.MatrixLinearNs422CardEqSubmodule
import Proofs.MatrixLinear.MatrixLinearNs1564MatrixLinear1128

noncomputable section

open MeasureTheory Set Filter Topology

namespace Arithmetic2.MilnorWood.Core
open PolynomialRingsNs1362 MatrixLinearNs422 MatrixLinearNs1564

theorem artin_galois_eq_lem_5028 : PolynomialRingsNs1872 := by
  intro _ _ hL n i X _ A U z hU hz
  obtain ⟨a, rfl⟩ := Quotient.mk''_surjective z
  choose e he using fun j (g : A.G) => (hL X A j).2.2.2.2.1 g
  have h_step_hyp_27034 : ∀ j g y, A.proj j (e j g y) = A.proj j y := by
    intro j g y
    induction y using Quotient.inductionOn' with
    | h b => rw [he]; exact A.principal.inv g b
  have h_step_hyp_21062 : ∀ j (h : i ≤ j) g y, A.matrix_linear_eq_lem_192 h (e j g y) = e i g (A.matrix_linear_eq_lem_192 h y) := by
    intro j h g y
    induction y using Quotient.inductionOn' with
    | h b => rw [he]; exact (he i g b).symm
  have h_step_hyp_3884 : IsCoveringMap (A.proj i) := (hL X A i).2.2.1
  set z : A.CoreArithmeticNs172 i := Quotient.mk'' a with h_step_hyp_18292
  set S := A.proj i ⁻¹' U.Ω with hS
  set F := A.proj i ⁻¹' {A.proj i z} with hF
  have h_card_le_hyp_56 : F.encard = (A.N i).index := ((hL X A i).2.1 (n + 1) U).2 _ hz
  have h_step_hyp_35148 : F.Finite := Set.finite_of_encard_eq_coe h_card_le_hyp_56
  set 𝒞 := (fun y => connectedComponentIn S y) '' F with h𝒞
  let _ : Fintype 𝒞 := (h_step_hyp_35148.image _).fintype
  have hG : ∀ y ∈ F, ∃ g, e i g z = y := by
    intro y hy
    obtain ⟨b, rfl⟩ := Quotient.mk''_surjective y
    obtain ⟨g, hg, -⟩ := A.principal.trans a b (mem_univ _) hy
    exact ⟨g, by rw [h_step_hyp_18292, he, hg]⟩
  have hK : ∀ k : 𝒞, ∃ g, connectedComponentIn S (e i g z) = k.1 := by
    rintro ⟨_, y, hy, rfl⟩
    obtain ⟨g, hg⟩ := hG y hy
    exact ⟨g, by rw [hg]⟩
  choose g hg using hK
  have h_mem_hyp_3180 : ∀ (k : 𝒞) y, e i (g k) y ∈ S ↔ y ∈ S := fun k y => by
    simp only [hS, mem_preimage, h_step_hyp_27034]
  have h_step_hyp_6472 : ∀ k : 𝒞, e i (g k) '' connectedComponentIn S z = k.1 := fun k => by
    rw [polynomial_rings_eq_lem_1822 S _ (h_mem_hyp_3180 k), hg]
  have hpI : ∀ (k : 𝒞) y, (U.pull (A.proj i)).p (e i (g k) y) = (U.pull (A.proj i)).p y := by
    intro k y
    show U.p (A.proj i _) = U.p (A.proj i _)
    rw [h_step_hyp_27034]
  have h0 : connectedComponentIn S z ⊆ S := connectedComponentIn_subset S z
  have polynomial_rings_eq_lem_148 : IsClopen ((↑) ⁻¹' connectedComponentIn S z : Set S) :=
    polynomial_rings_prop_lem_118 hU.1 h_step_hyp_3884 z
  have h_step_hyp_16474 : ∀ (k k' : 𝒞) y y', y ∈ connectedComponentIn S z → y' ∈ connectedComponentIn S z →
      e i (g k) y = e i (g k') y' → k = k' := by
    intro k k' y y' hy hy' h_step_hyp_19990
    have h1 : e i (g k) y ∈ k.1 := h_step_hyp_6472 k ▸ mem_image_of_mem _ hy
    have h2 : e i (g k) y ∈ k'.1 := by rw [h_step_hyp_19990, ← h_step_hyp_6472 k']; exact mem_image_of_mem _ hy'
    have c1 : k.1 = connectedComponentIn S (e i (g k) y) := by
      rw [← hg k] at h1 ⊢; exact connectedComponentIn_eq h1
    have c2 : k'.1 = connectedComponentIn S (e i (g k) y) := by
      rw [← hg k'] at h2 ⊢; exact connectedComponentIn_eq h2
    exact Subtype.ext (c1.trans c2.symm)
  have h_exists_hyp_220 : ∀ w ∈ S, ∃ k : 𝒞, ∃ y₀ ∈ connectedComponentIn S z, e i (g k) y₀ = w := by
    intro w hw
    obtain ⟨y, hy, hyw⟩ := polynomial_rings_exists_lem_842 hU h_step_hyp_3884 hw hz
    have polynomial_rings_eq_lem_5492 : y ∈ F := hy
    refine ⟨⟨_, mem_image_of_mem _ polynomial_rings_eq_lem_5492⟩, ?_⟩
    have hw' : w ∈ e i (g ⟨_, mem_image_of_mem _ polynomial_rings_eq_lem_5492⟩) '' connectedComponentIn S z := by
      rw [h_step_hyp_6472]
      show w ∈ connectedComponentIn S y
      rw [← connectedComponentIn_eq hyw]
      exact mem_connectedComponentIn hw
    obtain ⟨y₀, hy₀, h⟩ := hw'
    exact ⟨y₀, hy₀, h⟩
  refine ⟨Fintype.card 𝒞, ?_, fun φ _ => ⟨?_, fun j h => ?_⟩⟩
  · rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    calc 𝒞.ncard ≤ F.ncard := Set.ncard_image_le h_step_hyp_35148
      _ = (A.N i).index := by rw [Set.ncard_def, h_card_le_hyp_56]; rfl
  · have hinv : ∀ (s ε : ℝ) (k : 𝒞) y, (s • (φ ∘ A.proj i + ε • (U.pull (A.proj i)).α)) (e i (g k) y) =
        (s • (φ ∘ A.proj i + ε • (U.pull (A.proj i)).α)) y := by
      intro s ε k y
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Function.comp_apply, MatrixLinearNs626.α, hpI, h_step_hyp_27034]
    have core_arithmetic_eq_lem_15176 := matrix_linear_eq_lem_6238 (U.pull (A.proj i)) ((U.pull (A.proj i)).comp z) (Fintype.card 𝒞)
      (φ ∘ A.proj i) fun s ε => (card_eq_lem_584 (U.pull (A.proj i)) (connectedComponentIn S z)
        (fun k => e i (g k)) hpI h_mem_hyp_3180 h0 polynomial_rings_eq_lem_148 h_step_hyp_16474 h_exists_hyp_220 _ (hinv s ε)).2
    exact core_arithmetic_eq_lem_15176.symm.le
  · have hcomp : A.proj i ∘ A.matrix_linear_eq_lem_192 h = A.proj j := ((hL X A j).2.2.2.2.2 i h).1
    have h_step_hyp_1952 : Continuous (A.matrix_linear_eq_lem_192 h) := ((hL X A j).2.2.2.2.2 i h).2.1.continuous
    have hreg : ((U.pull (A.proj i)).comp z).pull (A.matrix_linear_eq_lem_192 h) =
        MatrixLinearNs626.mk (A.matrix_linear_eq_lem_192 h ⁻¹' connectedComponentIn S z) (U.pull (A.proj j)).p U.Δ := by
      show MatrixLinearNs626.mk _ ((U.p ∘ A.proj i) ∘ A.matrix_linear_eq_lem_192 h) U.Δ = MatrixLinearNs626.mk _ (U.p ∘ A.proj j) U.Δ
      rw [← hcomp]; rfl
    have h_le_hyp_14680 : ∀ (k : 𝒞) y, (U.pull (A.proj j)).p (e j (g k) y) = (U.pull (A.proj j)).p y := by
      intro k y
      show U.p (A.proj j _) = U.p (A.proj j _)
      rw [h_step_hyp_27034]
    have h_step_hyp_34594 : ∀ (k : 𝒞) y, e j (g k) y ∈ (U.pull (A.proj j)).Ω ↔ y ∈ (U.pull (A.proj j)).Ω := by
      intro k y
      show A.proj j _ ∈ U.Ω ↔ A.proj j _ ∈ U.Ω
      rw [h_step_hyp_27034]
    have h_subset_hyp_246 : A.matrix_linear_eq_lem_192 h ⁻¹' connectedComponentIn S z ⊆ (U.pull (A.proj j)).Ω := by
      intro y hy
      show A.proj j y ∈ U.Ω
      rw [← hcomp]; exact h0 hy
    have h_step_hyp_21520 : IsClopen ((↑) ⁻¹' (A.matrix_linear_eq_lem_192 h ⁻¹' connectedComponentIn S z) : Set (U.pull (A.proj j)).Ω) :=
      have h_step_hyp_58852 : ∀ y : (U.pull (A.proj j)).Ω, A.matrix_linear_eq_lem_192 h y.1 ∈ S := fun y => by
        show A.proj i (A.matrix_linear_eq_lem_192 h y) ∈ U.Ω
        rw [← Function.comp_apply (f := A.proj i), hcomp]; exact y.2
      polynomial_rings_eq_lem_148.preimage (f := fun y : (U.pull (A.proj j)).Ω => (⟨A.matrix_linear_eq_lem_192 h y, h_step_hyp_58852 y⟩ : S))
        (Continuous.subtype_mk (h_step_hyp_1952.comp continuous_subtype_val) h_step_hyp_58852)
    have h_step_hyp_25944 : ∀ (k k' : 𝒞) y y', y ∈ A.matrix_linear_eq_lem_192 h ⁻¹' connectedComponentIn S z →
        y' ∈ A.matrix_linear_eq_lem_192 h ⁻¹' connectedComponentIn S z → e j (g k) y = e j (g k') y' → k = k' := by
      intro k k' y y' hy hy' h_step_hyp_19990
      refine h_step_hyp_16474 k k' _ _ hy hy' ?_
      rw [← h_step_hyp_21062, ← h_step_hyp_21062, h_step_hyp_19990]
    have h_mem_hyp_4098 : ∀ y ∈ (U.pull (A.proj j)).Ω, ∃ k : 𝒞, ∃ y₀ ∈ A.matrix_linear_eq_lem_192 h ⁻¹' connectedComponentIn S z,
        e j (g k) y₀ = y := by
      intro y hy
      have hyS : A.matrix_linear_eq_lem_192 h y ∈ S := by
        show A.proj i (A.matrix_linear_eq_lem_192 h y) ∈ U.Ω
        rw [← Function.comp_apply (f := A.proj i), hcomp]; exact hy
      obtain ⟨k, y₀, hy₀, hk⟩ := h_exists_hyp_220 _ hyS
      refine ⟨k, (e j (g k)).symm y, ?_, by simp⟩
      have : e i (g k) (A.matrix_linear_eq_lem_192 h ((e j (g k)).symm y)) = e i (g k) y₀ := by
        rw [← h_step_hyp_21062, Homeomorph.apply_symm_apply, hk]
      show A.matrix_linear_eq_lem_192 h ((e j (g k)).symm y) ∈ connectedComponentIn S z
      rw [(e i (g k)).injective this]; exact hy₀
    have := (card_eq_lem_584 (U.pull (A.proj j)) (A.matrix_linear_eq_lem_192 h ⁻¹' connectedComponentIn S z)
      (fun k => e j (g k)) h_le_hyp_14680 h_step_hyp_34594 h_subset_hyp_246 h_step_hyp_21520 h_step_hyp_25944 h_mem_hyp_4098 (φ ∘ A.proj j) fun k y => by
        simp only [Function.comp_apply, h_step_hyp_27034]).1
    rw [hreg, this]
    exact le_rfl

end Arithmetic2.MilnorWood.Core
