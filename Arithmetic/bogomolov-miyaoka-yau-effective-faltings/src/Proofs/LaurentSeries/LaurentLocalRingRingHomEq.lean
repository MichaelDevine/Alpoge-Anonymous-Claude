import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.General.AuxLemmas773

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs4853

open AuxNs204 (AuxNs66)
open AuxNs5779 (polyComplexEventuallyDef_2 complexAnalyticEventuallyDef_20)
open AuxNs204 (AuxNs66)
open AuxNs5779 (polyComplexEventuallyDef_2 complexAnalyticEventuallyDef_20)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace AuxNs4509

variable {S K : Type} [CommRing S] [CommRing K] {g : ℕ}

theorem aux_lem_462 (ρ : S →+* K) (hρ : Function.Injective ρ) {x y : S⸨X⸩}
    (h : x.map ρ = y.map ρ) : x = y := by
  ext n
  apply hρ
  have := congrArg (fun z : K⸨X⸩ => z.coeff n) h
  simpa using this

def aux_decl_402 (ρ : S →+* K) : S⸨X⸩ →+ K⸨X⸩ where
  toFun x := x.map ρ
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem map_smul' (ρ : S →+* K) (a : S) (x : S⸨X⸩) : (a • x).map ρ = ρ a • x.map ρ := by
  ext n
  simp [HahnSeries.coeff_smul]

theorem sum_eq_of_laurent_ring_hom_lem (ρ : S →+* K) (hρ : Function.Injective ρ) (b : ℕ → S) (F : ℕ → S⸨X⸩) :
    (∑ᶠ l, b l • F l).map ρ = ∑ᶠ l, ρ (b l) • (F l).map ρ := by
  have h_step_55675 : (fun l => ρ (b l) • (F l).map ρ) = fun l => aux_decl_402 ρ (b l • F l) := by
    funext l
    simp [aux_decl_402, map_smul']
  rw [h_step_55675]
  show aux_decl_402 ρ _ = _
  by_cases hfin : (Function.support fun l => b l • F l).Finite
  · exact (aux_decl_402 ρ).map_finsum hfin
  · have hs : (Function.support fun l => aux_decl_402 ρ (b l • F l)) =
        Function.support fun l => b l • F l := by
      ext l
      simp only [Function.mem_support, ne_eq]
      constructor
      · intro h h0
        apply h
        rw [h0]
        exact map_zero _
      · intro h h0
        apply h
        apply aux_lem_462 ρ hρ
        rw [show (b l • F l).map ρ = aux_decl_402 ρ (b l • F l) from rfl, h0]
        exact (map_zero (aux_decl_402 ρ)).symm
    rw [finsum_of_infinite_support hfin, finsum_of_infinite_support (by rwa [hs])]
    exact map_zero _

theorem aux_sym_188 (aux_sym_3452 : AuxNs4260) (ρ : S →+* K) (hρ : Function.Injective ρ) (C₀ : AuxStruct209 S g)
    (hC₀ : C₀.AuxNs91) (w : S⸨X⸩) (hw : w.map ρ ∈ (C₀.map ρ).ring) : w ∈ C₀.ring := by
  have hB := aux_sym_3452 S g C₀ hC₀
  have hV : (C₀.map ρ).AuxNs91 := (hB.2.2.2.2.2.1 K ρ).1
  have h1 := ((aux_sym_3452 K g (C₀.map ρ) hV).1 (w.map ρ)).1 hw
  refine (hB.1 w).2 (aux_lem_462 ρ hρ ?_)
  rw [sum_eq_of_laurent_ring_hom_lem ρ hρ]
  exact h1

theorem aux_lem_12172 (hg : 0 < g) : 2 * g ∣ small g := by
  unfold small
  apply Nat.dvd_factorial (by omega)
  calc 2 * g ≤ 4 * g + 2 := by omega
    _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

end AuxNs4509

theorem AuxNs4509 : auxDef_10419 := by
  intro cells
  have cl := cells.aux_sym_10313.aux_sym_7914
  have aux_sym_638 := cells.aux_sym_10313.root
  have aux_sym_3452 := cells.aux_sym_10313.aux_sym_9134
  intro K _ g C D μ Φ hg hiso hD
  classical
  have hsymm : auxDef_8378 μ⁻¹ Φ.symm := (((cl K).2 μ).2 Φ hiso.1).1
  have h_step_46416 : ∀ m < -((2 * g : ℕ) : ℤ),
      (HahnSeries.single (-((2 * g : ℕ) : ℤ)) (1 : K)).coeff m = 0 :=
    fun m hm => HahnSeries.coeff_single_of_ne (ne_of_lt hm)
  have hz := hsymm (-((2 * g : ℕ) : ℤ)) _ h_step_46416
  set z : K⸨X⸩ := Φ.symm (HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1) with h_step_4499
  refine ⟨(Finset.range (2 * g + 1)).image (fun l : ℕ => z.coeff (-(l : ℤ))), ?_⟩
  intro S _ ρ C₀ D₀ μ₀ hρ hT h_step_41736 hC₀ h_step_19176 hC hD' hμ
  subst hC hD'
  have hB := aux_sym_3452 S g C₀ hC₀
  have hBD := aux_sym_3452 S g D₀ h_step_19176
  have h_step_31245 : (C₀.map ρ).AuxNs91 := (hB.2.2.2.2.2.1 K ρ).1
  have h_step_29615 : z ∈ (C₀.map ρ).ring := by
    have h1 : (D₀.map ρ).f (2 * g) ∈ (D₀.map ρ).ring := Algebra.subset_adjoin ⟨2 * g, rfl⟩
    rw [← hiso.2] at h1
    obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 h1
    have hxe' : Φ x = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
      rw [← hD]
      simpa using hxe
    have : z = x := by
      rw [h_step_4499, ← hxe', AlgEquiv.symm_apply_apply]
    rw [this]
    exact hx
  have aux_sym_7472 : ∀ l : ℕ, z.coeff (-(l : ℤ)) ∈ Set.range ρ := by
    intro l
    by_cases hl : l ≤ 2 * g
    · exact hT (Finset.mem_coe.2 (Finset.mem_image.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩))
    · have h0 : z.coeff (-(l : ℤ)) = 0 := (hz.1 _ (by push_cast; omega))
      exact ⟨0, by rw [h0, map_zero]⟩
  let a : ℕ → S := fun l => (aux_sym_7472 l).choose
  have ha : ∀ l, ρ (a l) = z.coeff (-(l : ℤ)) := fun l => (aux_sym_7472 l).choose_spec
  let z₀ : S⸨X⸩ := ∑ᶠ l, a l • C₀.f l
  have h_step_38189 : z₀.map ρ = z := by
    have aux_sym_4200 := ((aux_sym_3452 K g _ h_step_31245).1 z).1 h_step_29615
    calc z₀.map ρ = ∑ᶠ l, ρ (a l) • (C₀.f l).map ρ := AuxNs4509.sum_eq_of_laurent_ring_hom_lem ρ hρ _ _
      _ = ∑ᶠ l : ℕ, z.coeff (-(l : ℤ)) • (C₀.map ρ).f l := by simp only [ha]; rfl
      _ = z := aux_sym_4200.symm
  have h_step_39465 : ∀ n, ρ (z₀.coeff n) = z.coeff n := by
    intro n
    rw [← h_step_38189]
    simp
  have h_step_8637 : z₀ ∈ C₀.ring :=
    AuxNs4509.aux_sym_188 aux_sym_3452 ρ hρ C₀ hC₀ z₀ (by rw [h_step_38189]; exact h_step_29615)
  have h_step_24216 : Units.map (ρ : S →* K) μ₀ = μ := Units.ext (by simpa using hμ)
  have h_step_4450 : ρ ((μ₀ ^ (-((2 * g : ℕ) : ℤ)) : Sˣ) : S) = ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) := by
    rw [← h_step_24216, ← map_zpow]
    rfl
  have hunit :
      ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) * ((μ⁻¹ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, ← mul_zpow, mul_inv_cancel, one_zpow, Units.val_one]
  let y₀ : S⸨X⸩ := ((μ₀ ^ (-((2 * g : ℕ) : ℤ)) : Sˣ) : S) • z₀
  have h_step_15511 : ∀ n, ρ (y₀.coeff n) = ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) * z.coeff n := by
    intro n
    simp only [y₀, HahnSeries.coeff_smul, smul_eq_mul, map_mul, h_step_4450, h_step_39465]
  have h_step_16576 : AuxNs2916 (2 * g) y₀ := by
    constructor
    · apply hρ
      rw [h_step_15511, hz.2, HahnSeries.coeff_single_same, mul_one, hunit, map_one]
    · intro n hn
      apply hρ
      rw [h_step_15511, hz.1 n hn, mul_zero, map_zero]
  have h2g : IsUnit (((2 * g : ℕ)) : S) := by
    obtain ⟨c, hc⟩ := AuxNs4509.aux_lem_12172 hg
    rw [hc, Nat.cast_mul] at h_step_41736
    exact isUnit_of_mul_isUnit_left h_step_41736
  obtain ⟨Ψ, ⟨hΨ, h_step_6933⟩, -⟩ := aux_sym_638 S (2 * g) y₀ (by omega) h2g h_step_16576
  obtain ⟨Λ, hΛ, h_step_36391⟩ := ((cl S).2 μ₀).1
  have h_step_53276 : auxDef_8378 μ₀ (Ψ.trans Λ) := by
    have := (((cl S).2 1).2 Ψ hΨ).2.1 μ₀ Λ hΛ
    rwa [one_mul] at this
  have h_step_21242 : z₀ = (((μ₀ ^ (-((2 * g : ℕ) : ℤ)) : Sˣ)⁻¹ : Sˣ) : S) • y₀ := by
    simp only [y₀, smul_smul, Units.inv_mul, one_smul]
  have h_step_15429 : (Ψ.trans Λ) z₀ = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    rw [AlgEquiv.trans_apply, h_step_21242, eq_of_laurent_alg_hom_lem_27, h_step_6933, eq_of_laurent_alg_hom_lem_27]
    ext n
    rw [HahnSeries.coeff_smul, h_step_36391, HahnSeries.coeff_single]
    split_ifs with h
    · subst h
      simp
    · simp
  obtain ⟨Φ', h_step_43071, h_step_17480⟩ := (((cl S).2 μ₀).2 (Ψ.trans Λ) h_step_53276).2.2.1 K ρ
  rw [h_step_24216] at h_step_43071
  have h_step_14379 : Φ' z = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    rw [← h_step_38189, h_step_17480, h_step_15429]
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
    split_ifs <;> simp
  have h_step_1519 : Φ z = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    rw [h_step_4499, AlgEquiv.apply_symm_apply]
  obtain ⟨Λ', h_step_46660, h_step_52729⟩ := ((cl K).2 μ⁻¹).1
  have hA : auxDef_8378 1 (Φ.trans Λ') := by
    have := (((cl K).2 μ).2 Φ hiso.1).2.1 μ⁻¹ Λ' h_step_46660
    rwa [mul_inv_cancel] at this
  have hA' : auxDef_8378 1 (Φ'.trans Λ') := by
    have := (((cl K).2 μ).2 Φ' h_step_43071).2.1 μ⁻¹ Λ' h_step_46660
    rwa [mul_inv_cancel] at this
  let aux_sym_5154 : K⸨X⸩ := ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) • z
  have h_step_20309 : AuxNs2916 (2 * g) aux_sym_5154 := by
    constructor
    · simp only [aux_sym_5154, HahnSeries.coeff_smul, smul_eq_mul]
      rw [hz.2, HahnSeries.coeff_single_same, mul_one, hunit]
    · intro n hn
      simp only [aux_sym_5154, HahnSeries.coeff_smul, smul_eq_mul]
      rw [hz.1 n hn, mul_zero]
  have h_step_10018 : IsUnit (((2 * g : ℕ)) : K) := by
    have := h2g.map ρ
    rwa [map_natCast] at this
  have aux_sym_9897 : ∀ F : K⸨X⸩ ≃ₐ[K] K⸨X⸩, F z = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 →
      (F.trans Λ') aux_sym_5154 = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    intro F hF
    rw [AlgEquiv.trans_apply, eq_of_laurent_alg_hom_lem_27, hF, eq_of_laurent_alg_hom_lem_27]
    ext n
    rw [HahnSeries.coeff_smul, h_step_52729, HahnSeries.coeff_single]
    split_ifs with h
    · subst h
      rw [smul_eq_mul, mul_one]
      exact hunit
    · simp
  obtain ⟨h_step_17131, -, huniq⟩ := aux_sym_638 K (2 * g) aux_sym_5154 (by omega) h_step_10018 h_step_20309
  have hAB : Φ.trans Λ' = Φ'.trans Λ' :=
    (huniq _ ⟨hA, aux_sym_9897 Φ h_step_1519⟩).trans (huniq _ ⟨hA', aux_sym_9897 Φ' h_step_14379⟩).symm
  have h_step_4284 : Φ' = Φ := by
    refine AlgEquiv.ext fun x => ?_
    apply Λ'.injective
    have := congrArg (fun F : K⸨X⸩ ≃ₐ[K] K⸨X⸩ => F x) hAB
    simpa using this.symm
  refine ⟨Ψ.trans Λ, h_step_53276, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    apply AuxNs4509.aux_sym_188 aux_sym_3452 ρ hρ D₀ h_step_19176
    show ((Ψ.trans Λ) x).map ρ ∈ _
    rw [← h_step_17480, h_step_4284, ← hiso.2]
    exact Subalgebra.mem_map.2 ⟨x.map ρ, (hB.2.2.2.2.2.1 K ρ).2.2.2.1 x hx, rfl⟩
  · intro hy
    refine Subalgebra.mem_map.2 ⟨(Ψ.trans Λ).symm y, ?_, by simp⟩
    apply AuxNs4509.aux_sym_188 aux_sym_3452 ρ hρ C₀ hC₀
    have h1 : Φ (((Ψ.trans Λ).symm y).map ρ) = y.map ρ := by
      rw [← h_step_4284, h_step_17480, AlgEquiv.apply_symm_apply]
    have h2 : y.map ρ ∈ (C₀.map ρ).ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩) := by
      rw [hiso.2]
      exact (hBD.2.2.2.2.2.1 K ρ).2.2.2.1 y hy
    obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 h2
    have h3 : ((Ψ.trans Λ).symm y).map ρ = x := by
      apply Φ.injective
      rw [h1]
      simpa using hxe.symm
    rw [h3]
    exact hx

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs4853
