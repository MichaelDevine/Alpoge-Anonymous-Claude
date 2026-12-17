import Proofs.IntermediateField.IntermediateFieldFinrankLinIndepEq

noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs4505
open AuxNs6291 IntermediateField AuxNs4238 AuxNs916
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (L : AuxNs2638)

omit [AuxNs699 k K] in
theorem aux_lem_25787 (A B : AuxNs84 k K) : (A + B).aux_sym_377 = A.aux_sym_377 + B.aux_sym_377 := by
  unfold AuxNs84.aux_sym_377; exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

omit [AuxNs699 k K] in
theorem finrank_le_of_submodule_lem_18 {S T : Submodule k K} [FiniteDimensional k T] (h : S ≤ T) :
    Module.finrank k S ≤ Module.finrank k T :=
  LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion h)
    (Submodule.inclusion_injective h)

include L

theorem aux_sym_177 {x y : K} (hP : auxDef_4562) (hxc : ∀ c : k, x ≠ algebraMap k K c)
    (htop : adjoin k ({x, y} : Set K) = ⊤) (n : ℕ) (hN : Module.finrank k⟮x⟯ K ≤ n)
    (hy : aux_sym_7568 k y ≤ n) (f : K) (D : ℕ) (hD : aux_sym_7568 k f + (n + 1) ^ 2 ≤ D) :
    ∃ c c' : Fin (D + 1) × Fin (Module.finrank k⟮x⟯ K) → k,
      (∑ p, c' p • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) ≠ 0 ∧
      f = (∑ p, c p • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) /
        ∑ p, c' p • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
  have hPl := hP k K
  obtain ⟨hrk, hpos⟩ := hPl.rank x hxc
  set N := Module.finrank k⟮x⟯ K with h_step_50861
  have hN1 : 0 < N := by omega
  let v : Fin (D + 1) × Fin N → K := fun p => x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)
  by_cases hf : f = 0
  · refine ⟨0, fun p => if p = (0, ⟨0, hN1⟩) then 1 else 0, ?_, ?_⟩
    · simp
    · simp [hf]
  obtain ⟨aux_sym_2678, h_step_41043, h_step_51708, hxE⟩ := (hPl.le x (aux_sym_7568 k x)).mp le_rfl
  obtain ⟨aux_sym_9597, h_step_45560, h_step_6878, h_step_40408⟩ := (hPl.le y (aux_sym_7568 k y)).mp le_rfl
  obtain ⟨aux_sym_4167, h_step_1275, h_step_48788, hfE⟩ := (hPl.le f (aux_sym_7568 k f)).mp le_rfl
  have h_step_48299 := aux_le_lem_931 aux_sym_2678 h_step_41043
  have h_step_38959 := aux_le_lem_931 aux_sym_9597 h_step_45560
  have h_step_52671 := aux_le_lem_931 aux_sym_4167 h_step_1275
  let E : AuxNs84 k K := (D : ℤ) • aux_sym_2678 + ((N : ℤ) - 1) • aux_sym_9597 + aux_sym_4167
  have h_step_30953 : E.aux_sym_377 = (D : ℤ) * aux_sym_2678.aux_sym_377 + ((N : ℤ) - 1) * aux_sym_9597.aux_sym_377 + aux_sym_4167.aux_sym_377 := by
    simp only [E]; rw [aux_lem_25787, aux_eq_lem_14604]
  have h_step_11403 : ∀ P, E P = (D : ℤ) * aux_sym_2678 P + ((N : ℤ) - 1) * aux_sym_9597 P + aux_sym_4167 P := by
    intro P; simp [E]
  have a3 : ∀ P, 0 ≤ aux_sym_4167 P := fun P => by simpa using Finsupp.le_def.mp h_step_1275 P
  have mono : ∀ (p : Fin (D + 1) × Fin N) (P : aux_sym_9762 k K),
      P.aux_decl_218 (-((D : ℤ) * aux_sym_2678 P + ((N : ℤ) - 1) * aux_sym_9597 P)) (v p) := by
    intro p P
    have hx := (L.aux_sym_3971 k K aux_sym_2678 x).mp hxE P
    have hy' := (L.aux_sym_3971 k K aux_sym_9597 y).mp h_step_40408 P
    have h1 := aux_sym_1014 L (aux_lem_27939 L hx p.1) (aux_lem_27939 L hy' p.2)
    apply aux_lem_27824 L h1
    have a1 : 0 ≤ aux_sym_2678 P := by simpa using Finsupp.le_def.mp h_step_41043 P
    have a2 : 0 ≤ aux_sym_9597 P := by simpa using Finsupp.le_def.mp h_step_45560 P
    have aux_sym_8407 : ((p.1 : ℕ) : ℤ) ≤ D := by have := p.1.2; omega
    have aux_sym_6691 : ((p.2 : ℕ) : ℤ) ≤ (N : ℤ) - 1 := by have := p.2.2; omega
    nlinarith
  let V := Submodule.span k (Set.range v)
  have h_step_33882 : V ≤ aux_sym_2217 k E := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, L.aux_sym_3971 k K]
    intro P
    exact aux_lem_27824 L (mono p P) (by rw [h_step_11403]; linarith [a3 P])
  let W := V.map (LinearMap.mulLeft k f)
  have h_step_25124 : W ≤ aux_sym_2217 k E := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, L.aux_sym_3971 k K]
    intro P
    have := aux_sym_1014 L ((L.aux_sym_3971 k K aux_sym_4167 f).mp hfE P) (mono p P)
    exact aux_lem_27824 L this (by rw [h_step_11403]; linarith)
  haveI := L.fld_1753 k K E
  have hli : LinearIndependent k v := (finrank_lin_indep_of_alg_hom_lem L hxc htop).comp
    (fun p : Fin (D + 1) × Fin N => ((p.1 : ℕ), p.2))
    (by intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) h.2)
  have hV : Module.finrank k V = (D + 1) * N := by
    rw [finrank_span_eq_card hli]; simp
  haveI : FiniteDimensional k V := Submodule.finiteDimensional_of_le h_step_33882
  have hW : Module.finrank k W = (D + 1) * N := by
    rw [← hV]
    exact (LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective _ (mul_right_injective₀ hf) V)).symm
  haveI : FiniteDimensional k W := Submodule.finiteDimensional_of_le h_step_25124
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hsup : Module.finrank k ↥(V ⊔ W) ≤ Module.finrank k (aux_sym_2217 k E) :=
    finrank_le_of_submodule_lem_18 (sup_le h_step_33882 h_step_25124)
  have h_step_4308 : 0 ≤ E.aux_sym_377 := by
    rw [h_step_30953]
    have : (0 : ℤ) ≤ (N : ℤ) - 1 := by omega
    positivity
  have hdim := L.fld_1456 k K E h_step_4308
  have hinf : V ⊓ W ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hsum
    rw [h_step_30953] at hdim
    have c1 : aux_sym_2678.aux_sym_377 ≤ N := by omega
    have c2 : aux_sym_9597.aux_sym_377 ≤ n := by omega
    have aux_sym_10146 : (N : ℤ) ≤ n := by exact_mod_cast hN
    have aux_sym_10046 : aux_sym_4167.aux_sym_377 + ((n : ℤ) + 1) ^ 2 ≤ D := by
      have : (aux_sym_7568 k f : ℤ) + ((n : ℤ) + 1) ^ 2 ≤ D := by exact_mod_cast hD
      linarith
    have aux_sym_4544 : (((D + 1) * N : ℕ) : ℤ) + ((D + 1) * N : ℕ) ≤ Module.finrank k (aux_sym_2217 k E) := by
      have := hsup; omega
    push_cast at aux_sym_4544
    nlinarith
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hwV, h_step_16462⟩ := Submodule.mem_inf.mp hw
  obtain ⟨u, hu, hfu⟩ := Submodule.mem_map.mp h_step_16462
  rw [LinearMap.mulLeft_apply] at hfu
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hfu; exact hw0 hfu.symm
  obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hu
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hwV
  refine ⟨c, c', ?_, ?_⟩
  · show ∑ p, c' p • v p ≠ 0
    rw [hc']; exact hu0
  · show f = (∑ p, c p • v p) / ∑ p, c' p • v p
    rw [hc, hc', ← hfu, mul_div_cancel_right₀ f hu0]

end aux_sym_5167.aux_sym_7037.AuxNs4505
