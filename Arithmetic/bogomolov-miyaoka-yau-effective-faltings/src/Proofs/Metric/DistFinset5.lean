import Proofs.Metric.DistFinset
import Proofs.Metric.DistFinset4

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs6151
open aux_sym_4249.aux_sym_1256 (aux_sym_352 aux_sym_9859)

theorem aux_lem_19304 : auxDef_7745 := by
  classical
  intro hM hT hX h_step_49945 A n S I₀ I y δ e m hI h_step_16022 h_step_19722
  have sub : aux_sym_1256.auxDef_10189 (aux_sym_9859 I₀) (aux_sym_9859 I) :=
    aux_lem_31701 ((aux_sym_1256.aux_sym_1069.of_finset_lem_354 I₀).mono (Finset.coe_subset.2 hI))
  have hK := hM S
  have h_step_27897 : ∀ (P : A.aux_sym_7730) (k : aux_sym_4202), A.auxDef_6224 P (k • y) = k • A.auxDef_6224 P y := fun P k => A.aux_lem_31005 P k y
  refine ⟨?_, fun h_step_4520 h aux_sym_2565 => ?_⟩
  · obtain ⟨aux_sym_10729, hB1, h1⟩ := h_step_19722
    obtain ⟨N₀, hN₀⟩ := aux_sym_5167.E.AuxNs96.aux_sym_8188.AuxNs284.AuxNs334 S.W (fun P J => P ∉ aux_sym_10729 →
        ∃ (Γ : Type) (V : aux_sym_1797 → Γ) (w : (A.aux_sym_81 P).M.F), DependsOn V (J : Set aux_sym_247) ∧
        Indep V (aux_sym_1256.aux_sym_9859 I) ∧
        (∀ h : aux_sym_4202, AuxNs5301 I₀ h → aux_decl_574 h V = V → h • w = w) ∧
        (∀ g : aux_sym_4202, AuxNs5301 I₀ g → Indep (aux_decl_574 g V) (aux_sym_352 V (aux_sym_9859 I₀)) → dist w (g • w) ≤ δ) ∧
        dist (A.auxDef_6224 P y) w ≤ e)
      (fun P J J' aux_sym_5952 hq hP => by
        obtain ⟨Γ, V, w, hE, h_step_12352⟩ := hq hP
        exact ⟨Γ, V, w, aux_sym_5167.E.AuxNs96.aux_sym_8188.AuxNs284.of_finset_lem_222 hE aux_sym_5952, h_step_12352⟩)
      (fun P hP => by
        by_cases h_step_55255 : P ∈ aux_sym_10729
        · exact ⟨∅, fun h => absurd h_step_55255 h⟩
        · obtain ⟨Γ, V, w, h_step_23585, h_step_12352⟩ := h1 P hP h_step_55255
          obtain ⟨J, aux_sym_5952⟩ := h_step_23585.1
          exact ⟨J, fun _ => ⟨Γ, V, w, aux_sym_5952, h_step_23585, h_step_12352⟩⟩)
    obtain ⟨g, K', hK', h_step_9502⟩ := aux_sym_1256.finset_exists_lem_3 ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
    have aux_sym_1538 : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxI
      · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
    have aux_sym_5488 : Disjoint K' ((I ∪ N₀) \ I) :=
      Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
    have hsub : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have aux_sym_5603 : aux_sym_5167.E.AuxNs96.auxDef_12172 I g := ⟨(I ∪ N₀) \ I ∪ K', aux_sym_1538, (aux_sym_1256.AuxNs4454.renaming h_step_9502).1⟩
    refine ⟨g, aux_sym_5603, ?_⟩
    obtain ⟨-, -, h_step_19766⟩ := hT S y (g • y) h_step_16022 (aux_lem_1427 S h_step_16022 g)
    have h_step_29999 : S.AuxNs6603 m fun P => ∃ (Γ : Type) (V : aux_sym_1797 → Γ) (w : (A.aux_sym_81 P).M.F),
        DependsOn V (N₀ : Set aux_sym_247) ∧ Indep V (aux_sym_1256.aux_sym_9859 I) ∧
        (∀ h : aux_sym_4202, AuxNs5301 I₀ h → aux_decl_574 h V = V → h • w = w) ∧
        (∀ g : aux_sym_4202, AuxNs5301 I₀ g → Indep (aux_decl_574 g V) (aux_sym_352 V (aux_sym_9859 I₀)) → dist w (g • w) ≤ δ) ∧ dist (A.auxDef_6224 P y) w ≤ e :=
      ⟨aux_sym_10729, hB1, fun P hP h_step_55255 => hN₀ P hP h_step_55255⟩
    refine hK.mono (hK.and h_step_29999 h_step_19766) le_rfl fun Q _ hQ => ?_
    obtain ⟨⟨Γ, V, w, h_step_29946, h_step_23585, hfix, aux_sym_4717, hdist⟩, -, h2b, -⟩ := hQ
    rw [h_step_27897 Q g] at h2b
    have h_step_55461 : DependsOn V ((I ∪ ((I ∪ N₀) \ I) : Finset aux_sym_247) : Set aux_sym_247) :=
      aux_sym_5167.E.AuxNs96.aux_sym_8188.AuxNs284.of_finset_lem_222 h_step_29946 (Finset.subset_union_right.trans hsub)
    obtain ⟨aux_sym_2360, free⟩ := hX V I ((I ∪ N₀) \ I) K' g aux_sym_1538 aux_sym_5488 h_step_55461 h_step_9502 h_step_23585
    have aux_sym_9338 := aux_sym_2360.mono hI
    have copy : Indep (aux_decl_574 g V) (aux_sym_352 V (aux_sym_9859 I)) := free.mono (fun _ _ e => e) fun _ _ e => Prod.ext (aux_lem_31701 h_step_55461 _ _ e)
      (aux_lem_31701 ((aux_sym_1256.aux_sym_1069.of_finset_lem_354 I).mono (Finset.coe_subset.2 Finset.subset_union_left)) _ _ e)
    refine ⟨Γ × Γ, aux_sym_352 (aux_decl_574 g V) V, w ⊞₂ g • w, (copy.aux_lem_58 h_step_23585).1, fun h aux_sym_2565 hh => ?_, fun g' h_step_43756 =>
      (h_step_49945 (A.aux_sym_81 Q) V I₀ w δ (h_step_23585.mono (fun _ _ e => e) sub) hfix aux_sym_4717).2 g g' aux_sym_9338 h_step_43756 (copy.mono (fun _ _ e => e)
        fun _ _ e => Prod.ext (congrArg Prod.fst e :) (sub _ _ (congrArg Prod.snd e))), ?_⟩
    · have hA : aux_decl_574 h (aux_decl_574 g V) = aux_decl_574 g V := congrArg (fun F : aux_sym_1797 → Γ × Γ => fun ω => (F ω).1) hh
      have hB : aux_decl_574 h V = V := congrArg (fun F : aux_sym_1797 → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h aux_sym_2565 hB
      have h_step_41195 : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) ((aux_sym_9338.aux_decl_130.mul aux_sym_2565).mul aux_sym_9338) (by
          change aux_decl_574 g⁻¹ (aux_decl_574 h (aux_decl_574 g V)) = V
          rw [hA]; exact funext fun ω => congrArg V (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := AuxStruct53.aux_eq_lem_10995 (A.aux_sym_81 Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, h_step_41195]
    · have aux_sym_903 := aux_sym_10020.dist_lem_19 (A.auxDef_6224 Q y) (g • A.auxDef_6224 Q y) w (g • w)
      have aux_sym_8407 := _root_.dist_smul g (A.auxDef_6224 Q y) w
      have aux_sym_9805 := dist_triangle (A.auxDef_6224 Q (y ⊞₂ g • y)) (A.auxDef_6224 Q y ⊞₂ g • A.auxDef_6224 Q y) (w ⊞₂ g • w)
      linarith
  ·
    obtain ⟨-, -, h_step_19766⟩ := hT S y (h • y) h_step_16022 (aux_lem_1427 S h_step_16022 h)
    obtain ⟨P, h_step_42658, ⟨Γ, V, x, h_step_23585, hfix, aux_sym_4717, hdist⟩, -, -, h_step_33282, -⟩ :=
      hK.aux_sym_7923 (hK.and h_step_19722 h_step_19766) h_step_4520
    rw [h_step_27897 P h] at h_step_33282
    have hx := (h_step_49945 (A.aux_sym_81 P) V I₀ x δ (h_step_23585.mono (fun _ _ e => e) sub) hfix aux_sym_4717).1 h aux_sym_2565
    have a1 := dist_triangle4 (A.auxDef_6224 P y) x (h • x) (h • A.auxDef_6224 P y)
    have aux_sym_8407 := _root_.dist_smul h x (A.auxDef_6224 P y)
    have aux_sym_6691 := dist_comm x (A.auxDef_6224 P y)
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887
