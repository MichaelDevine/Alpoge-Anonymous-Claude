import Proofs.Scheme.SchemeDerivationAlgHom
import Proofs.Valuation.ValuationDerivationAlgHomLt
import Proofs.Valuation.ValuationDerivationMatrix6
import Proofs.Valuation.ValuationDerivationAlgHomEq4

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900.aux_sym_7915 aux_sym_5167.AuxNs1900.aux_sym_5576 aux_sym_5167.AuxNs1900.aux_sym_3200 aux_sym_5167.AuxNs1900.aux_sym_3252 aux_sym_5167.AuxNs1900.AuxNs406

theorem aux_lem_23659 : auxDef_265 := by
  intro K F _ _ _ _ _ _ D a la h2
  show aux_sym_4585 D → AuxStruct10 D a la → AuxNs218 D a la
  intro hW hs G μ κ π aux_sym_3129 aux_sym_2778 hG hμ hμ1 hsi h_step_37917 hκ hy0 hy1 aux_sym_8119
  have hπ : π ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hκ
    nlinarith [norm_nonneg (2 * κ), sq_nonneg μ]
  have hD : D (a 1) ≠ 0 := by
    have := hs.aux_sym_3958.aux_sym_8187 1 3 (by decide)
    intro h; apply this
    rw [aux_sym_68, hs.one, Derivation.map_one_eq_zero, h]; ring
  have aux_sym_9449 : a 1 ≠ 0 := hs.aux_sym_3958.ne 1
  let Y : (F → F) → F := fun δ => (algebraMap K F κ * AuxNs2214.aux_sym_3 D δ a 3 / algebraMap K F la - aux_sym_3129) / algebraMap K F π
  let Y' : (F → F) → F := fun δ =>
    (-(algebraMap K F κ * AuxNs2214.aux_sym_3 D δ a 1) / (a 1 * algebraMap K F la) - aux_sym_2778) / algebraMap K F π
  let base : Set F := {1, a 1, aux_sym_3129, aux_sym_2778} ∪ Set.range a ∪ Set.range (fun aux_sym_9412 : Fin 4 × Fin 4 => aux_sym_9366 D a la aux_sym_9412.1 aux_sym_9412.2) ∪
    Prod.snd '' G
  let aux_sym_10853 : (F → F) → Set F := fun δ => {a 1, (a 1)⁻¹, algebraMap K F (8 * κ / π), Y δ, Y' δ, Y δ / 1 ^ 3,
    Y' δ / 1 ^ 3, Y δ / a 1 ^ 3, Y' δ / a 1 ^ 3} ∪ Set.range a ∪
    Set.range (fun aux_sym_9412 : Fin 4 × Fin 4 => aux_sym_9366 D a la aux_sym_9412.1 aux_sym_9412.2) ∪ Prod.snd '' G ∪ (fun s : ℕ × F => s.2 / a 1 ^ s.1) '' G
  have hbf : base.Finite :=
    (((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_range _)).union (hG.image _)
  have htf : ∀ δ, (aux_sym_10853 δ).Finite := fun δ =>
    ((((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_range _)).union (hG.image _)).union (hG.image _)
  obtain ⟨C, ⟨core⟩, aux_sym_7077, hcov, hlast⟩ := hW base aux_sym_10853 hbf htf
  have hN : ∀ x, norm_aux K (C.S x).aux_sym_6643 := fun x => (aux_sym_7077 x).2
  have hc : ∀ x, aux_sym_6426.auxDef_7427 (C.S x) ∅ := fun x => (aux_sym_7077 x).1
  have h1 : (1 : F) ∈ base := by simp [base]
  have aux_sym_4153 : a 1 ∈ base := by simp [base]
  have hab : ∀ i, a i ∈ base := fun i => by simp [base]
  have hpb : ∀ i j, aux_sym_9366 D a la i j ∈ base := fun i j => Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have hyb : aux_sym_3129 ∈ base ∧ aux_sym_2778 ∈ base := ⟨by simp [base], by simp [base]⟩
  have h_step_4260 : ∀ s ∈ G, s.2 ∈ base := fun s hs => Or.inr ⟨s, hs, rfl⟩
  have h_step_23726 : ∀ δ, a 1 ∈ aux_sym_10853 δ ∧ (a 1)⁻¹ ∈ aux_sym_10853 δ := fun δ => ⟨by simp [aux_sym_10853], by simp [aux_sym_10853]⟩
  have hcov' : ∀ w ∈ AuxNs417 K (a 1), ∃ x, (C.S x).aux_sym_6643.IsEquiv w := fun w hw =>
    hcov (a 1) aux_sym_4153 1 h1 w (by rwa [div_one])
  obtain ⟨x0, hx0⟩ := exists_of_complex_lem_34 C core hN h1 aux_sym_4153 (fun δ => (h_step_23726 δ).1) hD
  obtain ⟨θ, hθ, hF, hF'⟩ : ∃ θ < 0, AuxStruct302 C Y (a 1) 3 θ ∧ AuxStruct302 C Y' (a 1) 3 θ :=
    ValuationDerivationNs18.lt_of_complex_norm_lem_5 C core hN hs h2 hμ hκ hπ hy0 hy1 h1 hab hpb hyb fun δ =>
      ⟨(h_step_23726 δ).1, (h_step_23726 δ).2, by simp [aux_sym_10853], fun i => Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))),
        fun i j => Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩)), by simp [aux_sym_10853, Y], by simp [aux_sym_10853, Y']⟩
  have aux_sym_10493 : ∀ z : C.V, ¬ complexDef_615 C (a 1) z → aux_sym_6360 ((C.S z).aux_sym_6643 (a 1)) = 0 → ∀ d, aux_sym_9748 ((C.S z).w d (a 1)) = 0 :=
    fun z hz h0 d => by rw [flat (C.S z) aux_sym_9449 (fun ⟨p, q⟩ => hz (aux_lem_11373 _ (hN z) p q)) h0 d, aux_lem_10182]
  have hsG : ∀ x, complexDef_615 C (a 1) x → (C.S x).aux_sym_6643 (a 1 ^ 7 * Y (C.S x).δ0 + Y' (C.S x).δ0) ≤ 1 := by
    intro x hx
    have L := ValuationDerivationNs10.aux_decl_348 (C.S x) hx hs h2 hμ hμ1 hsi h_step_37917 hκ hπ aux_sym_3129 aux_sym_2778
    have hs1 : (C.S x).aux_sym_6643 ((algebraMap K F κ * aux_sym_2758 a ^ 2 * aux_sym_9366 D a la 0 2 / 2 - a 1 ^ 7 * aux_sym_3129 - aux_sym_2778) /
        algebraMap K F π) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hπ)))]
      exact aux_sym_8119 _ hx π le_rfl
    rw [show a 1 ^ 7 * Y (C.S x).δ0 + Y' (C.S x).δ0 =
      (algebraMap K F κ * aux_sym_2758 a ^ 2 * aux_sym_9366 D a la 0 2 / 2 - a 1 ^ 7 * aux_sym_3129 - aux_sym_2778) / algebraMap K F π -
      ((algebraMap K F κ * aux_sym_2758 a ^ 2 * aux_sym_9366 D a la 0 2 / 2 - a 1 ^ 7 * aux_sym_3129 - aux_sym_2778) / algebraMap K F π -
        a 1 ^ 7 * Y (C.S x).δ0 - Y' (C.S x).δ0) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hs1 L.le)
  have hb := aux_le_lem_2682 hF hF' hθ aux_sym_9449 aux_sym_4153 aux_sym_10493 hx0 hsG
  refine ⟨aux_sym_288 hc hcov' ⟨x0, hx0⟩, aux_sym_1605 core hN hc hcov' ⟨x0, hx0⟩ G hD h1 aux_sym_4153 h_step_4260
    (fun δ => ⟨(h_step_23726 δ).1, (h_step_23726 δ).2, fun s hs => ⟨Or.inl (Or.inr ⟨s, hs, rfl⟩), Or.inr ⟨s, hs, rfl⟩⟩⟩) hlast,
    fun x => Y (C.S x.1).δ0, fun x => Y' (C.S x.1).δ0,
    aux_lem_11266 hN hc hcov' ⟨x0, hx0⟩ hF hθ aux_sym_9449 aux_sym_4153 (fun δ => by simp [aux_sym_10853]) (fun δ => by simp [aux_sym_10853])
      (fun z => (hb z).1) hlast,
    aux_lem_11266 hN hc hcov' ⟨x0, hx0⟩ hF' hθ aux_sym_9449 aux_sym_4153 (fun δ => by simp [aux_sym_10853]) (fun δ => by simp [aux_sym_10853])
      (fun z => (hb z).2) hlast,
    fun x => ValuationDerivationNs10.aux_decl_348 (C.S x.1) x.2 hs h2 hμ hμ1 hsi h_step_37917 hκ hπ aux_sym_3129 aux_sym_2778⟩

end aux_sym_5167.AuxNs1900
