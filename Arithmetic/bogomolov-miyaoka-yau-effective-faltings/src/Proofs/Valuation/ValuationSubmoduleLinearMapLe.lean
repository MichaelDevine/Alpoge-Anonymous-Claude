import Proofs.IntermediateField.IntermediateFieldKaehlerMatrix
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

namespace AuxNs5710

open Module AuxNs6291 AuxNs4727
open scoped NNReal Classical

variable {L Ω K W : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
  [AddCommGroup W] [Module K W]

theorem le_of_linear_map_finset_lem (V : ValuationSubring K) (G : Finset W) (f : W →ₗ[K] K) {a : V.ValueGroup}
    (h : ∀ g ∈ G, V.valuation (f g) ≤ a) {w : W} (hw : w ∈ aux_sym_5846 G V) : V.valuation (f w) ≤ a := by
  induction hw using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact (V.valuation.map_add _ _).trans (max_le hy hz)
  | smul c y _ hy =>
    have : c • y = (c : K) • y := rfl
    rw [this, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one c)).trans hy

theorem aux_eq_lem_1787 {r : ℕ} {j : Fin (r + 2)} (hj : (Fin.last r).castSucc < j) : j = Fin.last (r + 1) := by
  have := j.isLt
  rw [Fin.lt_def, Fin.val_castSucc, Fin.val_last] at hj
  exact Fin.ext (by rw [Fin.val_last]; omega)

def aux_sym_14 {r : ℕ} (e : Basis (Fin (r + 2)) K W) (g : W) : W →ₗ[K] K :=
  e.repr g (Fin.last r).castSucc • e.coord (Fin.last (r + 1)) -
    e.repr g (Fin.last (r + 1)) • e.coord (Fin.last r).castSucc

theorem aux_eq_lem_2273 {r : ℕ} (e : Basis (Fin (r + 2)) K W) (g h : W) :
    aux_sym_14 e g h = e.repr g (Fin.last r).castSucc * e.repr h (Fin.last (r + 1)) -
      e.repr g (Fin.last (r + 1)) * e.repr h (Fin.last r).castSucc := by
  simp [aux_sym_14]

variable [IsAlgClosed K] {r : ℕ} {G : Finset W} {e : Basis (Fin (r + 2)) K W} {M : Fin (r + 2) → AuxNs190 K}

theorem aux_le_lem_2809 (hS : AuxNs1675 L Ω G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    (∀ g ∈ G, V.valuation (e.repr g (Fin.last _)) ≤ aux_decl_53 (M (Fin.last _)) V) ∧
      ∃ g ∈ G, V.valuation (e.repr g (Fin.last _)) = aux_decl_53 (M (Fin.last _)) V := by
  obtain ⟨u, hu⟩ := aux_lem_7490 (M (Fin.last _)) V
  have hu0 := aux_ne_zero_lem_173 hu
  rw [← aux_iff_lem_112.mp hu]
  have hle : ∀ g ∈ G, V.valuation (e.repr g (Fin.last _)) ≤ V.valuation u := fun g hg =>
    (aux_lem_474 V hu0).2 (hS.2 V hV _ u _ hu ⟨g, Submodule.subset_span hg,
      fun j hj => absurd hj (not_lt.2 (Fin.le_last j)), rfl⟩)
  refine ⟨hle, ?_⟩
  obtain ⟨w, hw, -, hwu⟩ := hS.1 V hV _ u hu
  rcases G.eq_empty_or_nonempty with rfl | aux_sym_8036
  · exfalso
    have : w = 0 := by simpa [aux_sym_5846] using hw
    exact hu0 (by simp [← hwu, this])
  obtain ⟨g, hg, hmax⟩ := G.exists_max_image (fun g => V.valuation (e.repr g (Fin.last _))) aux_sym_8036
  refine ⟨g, hg, le_antisymm (hle g hg) ?_⟩
  have := le_of_linear_map_finset_lem V G (e.coord (Fin.last _)) (a := V.valuation (e.repr g (Fin.last _)))
    (fun g' hg' => by simpa using hmax g' hg') hw
  simpa [hwu] using this

theorem aux_eq_zero_lem_1586 (hS : AuxNs1675 L Ω G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    (∀ w ∈ aux_sym_5846 G V, e.repr w (Fin.last _) = 0 →
      V.valuation (e.repr w (Fin.last r).castSucc) ≤ aux_decl_53 (M (Fin.last r).castSucc) V) ∧
    ∃ w ∈ aux_sym_5846 G V, e.repr w (Fin.last _) = 0 ∧
      V.valuation (e.repr w (Fin.last r).castSucc) = aux_decl_53 (M (Fin.last r).castSucc) V := by
  obtain ⟨u, hu⟩ := aux_lem_7490 (M (Fin.last r).castSucc) V
  rw [← aux_iff_lem_112.mp hu]
  obtain ⟨w, hw, hz, hwu⟩ := hS.1 V hV _ u hu
  refine ⟨fun w' hw' h0 => (aux_lem_474 V (aux_ne_zero_lem_173 hu)).2 (hS.2 V hV _ u _ hu ⟨w', hw', fun j hj => ?_, rfl⟩),
    w, hw, hz _ (Fin.castSucc_lt_last _), by rw [hwu]⟩
  rw [aux_eq_lem_1787 hj]
  exact h0

theorem aux_le_lem_3738 (hS : AuxNs1675 L Ω G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    (∀ g ∈ G, ∀ h ∈ G, V.valuation (aux_sym_14 e g h) ≤
      aux_decl_53 (M (Fin.last _)) V * aux_decl_53 (M (Fin.last r).castSucc) V) ∧
    ∃ g ∈ G, ∃ h ∈ G, V.valuation (aux_sym_14 e g h) =
      aux_decl_53 (M (Fin.last _)) V * aux_decl_53 (M (Fin.last r).castSucc) V := by
  obtain ⟨hle, g₁, hg₁, h₁⟩ := aux_le_lem_2809 hS hV
  obtain ⟨hle', w₀, hw₀, hl₀, h₀⟩ := aux_eq_zero_lem_1586 hS hV
  set a := e.repr g₁ (Fin.last (r + 1)) with h_step_6211
  have ha : a ≠ 0 := fun h => aux_ne_zero_lem_924 (M _) V (by rw [← h₁, h, map_zero])
  have red : ∀ g ∈ G, ∃ α ∈ V, V.valuation (e.repr g (Fin.last r).castSucc -
      α * e.repr g₁ (Fin.last r).castSucc) ≤ aux_decl_53 (M (Fin.last r).castSucc) V ∧
      e.repr g (Fin.last (r + 1)) = α * a := by
    intro g hg
    have hα : e.repr g (Fin.last (r + 1)) / a ∈ V := (aux_lem_474 V ha).1 (h₁ ▸ hle g hg)
    refine ⟨_, hα, ?_, by field_simp⟩
    have hmem : g - (e.repr g (Fin.last (r + 1)) / a) • g₁ ∈ aux_sym_5846 G V :=
      Submodule.sub_mem _ (Submodule.subset_span hg) (aux_lem_24988 hα (Submodule.subset_span hg₁))
    have h0 : e.repr (g - (e.repr g (Fin.last (r + 1)) / a) • g₁) (Fin.last _) = 0 := by
      simp only [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, ← h_step_6211]
      field_simp
      ring
    simpa using hle' _ hmem h0
  have key : ∀ γ ∈ V, ∀ y : K, V.valuation y ≤ aux_decl_53 (M (Fin.last r).castSucc) V →
      V.valuation (γ * a * y) ≤ aux_decl_53 (M (Fin.last _)) V * aux_decl_53 (M (Fin.last r).castSucc) V := by
    intro γ hγ y hy
    rw [map_mul, map_mul, mul_assoc, h₁]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 hγ)).trans (mul_le_mul' le_rfl hy)
  have aux_sym_10764 : ∀ g ∈ G, ∀ h ∈ G, V.valuation (aux_sym_14 e g h) ≤
      aux_decl_53 (M (Fin.last _)) V * aux_decl_53 (M (Fin.last r).castSucc) V := by
    intro g hg h hh
    obtain ⟨α, hα, hg', hgl⟩ := red g hg
    obtain ⟨β, hβ, hh', h_step_53483⟩ := red h hh
    have e1 : aux_sym_14 e g h = β * a * (e.repr g (Fin.last r).castSucc - α * e.repr g₁ (Fin.last r).castSucc) -
        α * a * (e.repr h (Fin.last r).castSucc - β * e.repr g₁ (Fin.last r).castSucc) := by
      rw [aux_eq_lem_2273, hgl, h_step_53483]; ring
    rw [e1]
    exact (V.valuation.map_sub _ _).trans (max_le (key β hβ _ hg') (key α hα _ hh'))
  refine ⟨aux_sym_10764, g₁, hg₁, ?_⟩
  have hw : V.valuation (aux_sym_14 e g₁ w₀) = aux_decl_53 (M (Fin.last _)) V * aux_decl_53 (M (Fin.last r).castSucc) V := by
    rw [aux_eq_lem_2273, hl₀, mul_zero, zero_sub, Valuation.map_neg, map_mul, ← h_step_6211, h₁, h₀]
  obtain ⟨h, hh, hmax⟩ := G.exists_mem_eq_sup ⟨g₁, hg₁⟩ fun h => V.valuation (aux_sym_14 e g₁ h)
  refine ⟨h, hh, le_antisymm (aux_sym_10764 g₁ hg₁ h hh) ?_⟩
  rw [← hw, ← hmax]
  exact le_of_linear_map_finset_lem V G (aux_sym_14 e g₁) (fun h' hh' => Finset.le_sup (f := fun h => V.valuation (aux_sym_14 e g₁ h)) hh') hw₀

omit [IsAlgClosed K] in
theorem of_linear_map_lem_14 [IsAlgClosed K] {t : Ω} {x : K} {B : AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ} (hB : AlgHomFinsuppStruct L t x B)
    {ι : Type} [Fintype ι] (s : ι → K) (D : AuxNs190 K) (h : ∀ V : ValuationSubring K, Over L Ω V →
      (∀ i, V.valuation (s i) ≤ aux_decl_53 D V) ∧ ∃ i, V.valuation (s i) = aux_decl_53 D V) :
    linearMapDef_14 L Ω B D := by
  have hs : s ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := (h ⊤ fun _ => ValuationSubring.mem_top _).2
    exact aux_ne_zero_lem_924 D ⊤ (by rw [← hi]; simp)
  have h_step_44515 : aux_sym_7859 L Ω D (aux_sym_205 s) := fun V hV => by
    rw [finset_eq_lem_95 hs]
    obtain ⟨hle, i, hi⟩ := h V hV
    exact le_antisymm (hi.symm.le.trans (Finset.le_sup (f := fun i => V.valuation (s i)) (Finset.mem_univ i)))
      (Finset.sup_le fun j _ => hle j)
  obtain ⟨S, -, hS⟩ := aux_lem_29859 hs
  intro E hE
  rw [hB.symm, h_step_44515.aux_sym_378.right hB E, hS, hB.symm]
  exact hB.aux_sym_3640 S E hE

end AuxNs5710

theorem aux_sym_2632 : auxDef_12879 := by
  intro _ _ _ L Ω K _ _ _ _ _ t x _ hx B hB W _ _ r G e M hS
  have := hx.closed
  refine ⟨AuxNs5710.of_linear_map_lem_14 hB (fun g : G => e.repr g.1 (Fin.last _)) _ fun V hV => ?_,
    AuxNs5710.of_linear_map_lem_14 hB (fun p : G × G => AuxNs5710.aux_sym_14 e p.1.1 p.2.1) _ fun V hV => ?_⟩
  · obtain ⟨hle, g, hg, h⟩ := AuxNs5710.aux_le_lem_2809 hS hV
    exact ⟨fun i => hle i.1 i.2, ⟨g, hg⟩, h⟩
  · obtain ⟨hle, g, hg, h, hh, e1⟩ := AuxNs5710.aux_le_lem_3738 hS hV
    rw [AuxNs4727.aux_lem_32305]
    exact ⟨fun p => hle p.1.1 p.1.2 p.2.1 p.2.2, (⟨g, hg⟩, ⟨h, hh⟩), e1⟩

end aux_sym_5167.AuxNs6225.AuxNs18
