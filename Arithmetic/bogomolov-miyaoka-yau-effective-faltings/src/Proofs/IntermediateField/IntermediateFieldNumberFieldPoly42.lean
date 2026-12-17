module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly24
public import Proofs.NumberField.NumberFieldPolyRingHom7
public import Proofs.IntermediateField.IntermediateFieldPolyRingHom6

@[expose] public section

noncomputable section

open NumberField Module Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace AuxStruct320

variable {s : AuxNs1294} {d : ℕ} {Ω : Type} (V : AuxStruct320 s d Ω)

abbrev ringHomAlgHomDef_54 (o : Ω) : V.AuxNs109 →+* (V.X o).aux_sym_354 :=
  (algebraMap (V.X o).F (V.X o).aux_sym_354).comp (V.aux_sym_42 o)

theorem alg_hom_of_poly_lem_15 (o : Ω) (p : V.AuxNs109[X][Y]) :
    p.map (mapRingHom (V.ringHomAlgHomDef_54 o)) =
      (p.map (mapRingHom (V.aux_sym_42 o))).map (mapRingHom (algebraMap (V.X o).F (V.X o).aux_sym_354)) := by
  rw [Polynomial.map_map, mapRingHom_comp]

end AuxStruct320

namespace AuxNs1083

variable {hT : AuxStruct81} {s : AuxNs1294} {d : ℕ} {Ω : Type}

theorem aux_ne_zero_lem_112 (hs : s.AuxNs670) (V : AuxNs1083 hT s d Ω) :
    ∃ (x : s.σ.AuxInd2 → V.AuxNs109) (y : s.β.CoeffInd → V.AuxNs109)
      (aux_sym_10258 : ∀ k : AuxNs175 s.σ.g, Fin (auxDef_6044 s.σ.g k.1) → auxDef_43 (k.1 * s.σ.auxDef_1669 ^ 2) → V.AuxNs109)
      (t : ∀ o, (V.X o).F) (W : s.σ.aux_sym_4509 → ∀ o, (V.X o).K),
      AuxNs38.Core x ∧ AuxNs4401.AuxNs364 y x ∧ (∀ k, AuxNs38.AuxNs348 x (fun a => s.basis ⟨k, a⟩) (aux_sym_10258 k)) ∧
      (∀ c o, (AuxNs38.aux_sym_4716 x c).map (mapRingHom (V.aux_sym_42 o)) = (V.C o).G c) ∧
      (∀ o, (AuxNs4401.polyCoeffSumDef_2 y).map (V.aux_sym_42 o) = (V.C o).π) ∧
      (∀ o i, V.aux_sym_42 o (AuxNs4401.auxDef_7728 y i) = (V.C o).a i) ∧ (∀ o, t o ≠ 0) ∧
      (∀ o i, W (s.basis i) o = V.f o i) ∧ (∀ o c j, W (s.σ.s c j) o = t o • auxDef_11738 (V.e o) (V.aux_sym_7090 c) j) ∧
      ∀ o c u, u ∉ Set.range s.β.auxDef_11165 →
        aevalAeval ((V.C o).aux_sym_10431 c) ((V.C o).aux_sym_2797 c) ((AuxNs38.aux_sym_1845 x c u).map (mapRingHom (V.aux_sym_42 o))) *
          aux_sym_1376 (V.X o).F (V.X o).x ((V.C o).aux_sym_10431 c) ^ s.σ.wt u =
        W u o * (V.C o).aux_sym_382 c ^ (s.σ.wt u * s.σ.auxDef_1669) := by
  classical
  obtain ⟨G, -, h_step_2180⟩ := V.aux_lem_26256
  obtain ⟨t, aux_sym_9449, aux_sym_8993⟩ := V.aux_lem_4866
  choose AuxStruct65 h_step_16341 using fun aux_sym_4629 : s.σ.Γ × Fin 3 => V.poly_exists_lem_3 h_step_2180 (by norm_num : 0 < 4) (aux_sym_8993 aux_sym_4629.1 aux_sym_4629.2)
  choose aux_sym_2733 h_step_16038 using fun i : auxDef_13761 s.σ.g =>
    V.poly_exists_lem_3 h_step_2180 (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.1 i.1.2).1) (V.bounded i)
  have hinj : Function.Injective (Sum.elim (fun aux_sym_4629 : s.σ.Γ × Fin 3 => s.σ.s aux_sym_4629.1 aux_sym_4629.2) s.basis) := hs.injective
  obtain ⟨W, hW⟩ : ∃ W : s.σ.aux_sym_4509 → ∀ o, (V.X o).K, W = Function.extend
      (Sum.elim (fun aux_sym_4629 : s.σ.Γ × Fin 3 => s.σ.s aux_sym_4629.1 aux_sym_4629.2) s.basis)
      (Sum.elim (fun aux_sym_4629 o => t o • auxDef_11738 (V.e o) (V.aux_sym_7090 aux_sym_4629.1) aux_sym_4629.2) fun i o => V.f o i) 0 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : s.σ.aux_sym_4509 → V.AuxNs109[X][Y], N = Function.extend
      (Sum.elim (fun aux_sym_4629 : s.σ.Γ × Fin 3 => s.σ.s aux_sym_4629.1 aux_sym_4629.2) s.basis) (Sum.elim AuxStruct65 aux_sym_2733) 0 := ⟨_, rfl⟩
  have h_step_39649 : ∀ o i, W (s.basis i) o = V.f o i := fun o i => by
    rw [hW]; exact congrFun (hinj.extend_apply _ _ (Sum.inr i)) o
  have h_step_16388 : ∀ o c j, W (s.σ.s c j) o = t o • auxDef_11738 (V.e o) (V.aux_sym_7090 c) j := fun o c j => by
    rw [hW]; exact congrFun (hinj.extend_apply _ _ (Sum.inl (c, j))) o
  have h_step_31419 : ∀ u, AuxNs5989 (s.σ.wt u * s.σ.auxDef_1669 ^ 2) (N u) ∧ ∀ o, W u o ∈ (V.X o).aux_sym_4787 (s.σ.wt u) ∧
      (V.X o).PolyStruct ((V.C o).aux_sym_10431 s.σ.aux_decl_918) ((V.C o).aux_sym_2797 s.σ.aux_decl_918)
        ((V.C o).G s.σ.aux_decl_918) (s.σ.wt u) (W u o) ((N u).map (mapRingHom (V.aux_sym_42 o))) := by
    intro u
    by_cases hu : ∃ z, Sum.elim (fun aux_sym_4629 : s.σ.Γ × Fin 3 => s.σ.s aux_sym_4629.1 aux_sym_4629.2) s.basis z = u
    · obtain ⟨z, rfl⟩ := hu
      rw [hW, hN, hinj.extend_apply, hinj.extend_apply]
      rcases z with ⟨c, j⟩ | i
      · simp only [Sum.elim_inl, s.σ.aux_sym_8720]
        exact ⟨(h_step_16341 (c, j)).1, fun o => ⟨(aux_sym_8993 c j).mem o, (h_step_16341 (c, j)).2 o⟩⟩
      · simp only [Sum.elim_inr, s.aux_sym_702]
        exact ⟨(h_step_16038 i).1, fun o => ⟨(V.bounded i).mem o, (h_step_16038 i).2 o⟩⟩
    · rw [hW, hN, Function.extend_apply' _ _ _ hu, Function.extend_apply' _ _ _ hu]
      refine ⟨fun i j h => absurd (by simp) h, fun o => ⟨zero_mem _, ⟨by simp, fun i j h => absurd (by simp) h,
        by simp⟩⟩⟩
  have hat := fun o => (V.C o).aux_decl_61 (aux_sym_9449 o) (fun u => ((h_step_31419 u).2 o).1) (fun u => ((h_step_31419 u).2 o).2)
    (fun c j => h_step_16388 o c j)
  have h_step_44322 : s.σ.AuxNs6811 V.ringHomAlgHomDef_54 (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).aux_sym_10431 s.σ.aux_decl_918))
      (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).aux_sym_2797 s.σ.aux_decl_918)) G N := by
    intro o
    simp only [V.alg_hom_of_poly_lem_15, h_step_2180]
    exact (hat o).1
  have hB : AuxNs52 V.ringHomAlgHomDef_54 := alg_hom_of_number_field_lem (fun o => (V.X o).F) V.J (fun o => (V.X o).aux_sym_354)
  obtain ⟨π, -, hπ⟩ := AuxNs2579.aux_lem_6329 (fun o => (V.C o).π) s.β.d (fun o => (V.C o).monic.2)
    V.aux_sym_10512
  have h_step_26663 : AuxNs5820 s.β.d π := AuxNs2579.ring_hom_lem_12.of_poly_lem_288 fun o => by
    rw [hπ o]; exact (V.C o).monic
  have h_step_43326 := V.alg_hom_of_poly_lem_13 hπ (a := fun i => ⟨fun o => (V.C o).a i, V.aux_sym_1144 i⟩) fun o i => rfl
  obtain ⟨x, y, h_step_20283, h_step_3386, h_step_32307, hnum, aux_sym_8159, aux_sym_1515, h_step_17478⟩ :=
    AuxNs4401.aux_lem_5303 s.β hs.aux_sym_9646 hs.aux_sym_2695 h_step_44322 hB (fun u => (h_step_31419 u).1) h_step_26663.1 h_step_26663.2 h_step_43326
  have hbasis : ∀ i, s.basis i ∉ Set.range s.β.auxDef_11165 := fun i ⟨l, hl⟩ => hs.ne l i hl
  have h_step_6366 : ∀ c j, s.σ.s c j ∉ Set.range s.β.auxDef_11165 := fun c j ⟨l, hl⟩ => hs.aux_sym_2695.ne c j l hl
  have hind : ∀ k : AuxNs175 s.σ.g, ∃ L : Fin (auxDef_6044 s.σ.g k.1) → auxDef_43 (k.1 * s.σ.auxDef_1669 ^ 2) → V.AuxNs109,
      AuxNs38.AuxNs348 x (fun a => s.basis ⟨k, a⟩) L := by
    intro k
    refine h_step_17478.aux_exists_lem_433 hB (fun a => s.aux_sym_702 ⟨k, a⟩) le_rfl fun o => ?_
    have hδ := left_ne_zero_of_mul_eq_one ((V.C o).alg_hom_eq_lem_191 s.σ.aux_decl_918)
    have hli := lin_indep_alg_hom_lem_2 (V.X o).aux_sym_354 (V.X o).L
      (V.reduced o k).linearIndependent
    have e : ∀ a, s.σ.polyDef_112 V.ringHomAlgHomDef_54
        (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).aux_sym_10431 s.σ.aux_decl_918))
        (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).aux_sym_2797 s.σ.aux_decl_918)) (AuxNs38.aux_sym_4716 x) o k.1
        (AuxNs38.polyDef_198 x (s.basis ⟨k, a⟩)) = algebraMap (V.X o).K (V.X o).L (V.f o ⟨k, a⟩) *
          aux_sym_1376 (V.X o).aux_sym_354 (algebraMap (V.X o).K (V.X o).L ((V.C o).aux_sym_10431 s.σ.aux_decl_918))
            (algebraMap (V.X o).K (V.X o).L (V.X o).x) ^ k.1 := by
      intro a
      have hN' := ((h_step_31419 (s.basis ⟨k, a⟩)).2 o).2
      rw [s.aux_sym_702, h_step_39649] at hN'
      simp only [AuxNs38.polyDef_112, AuxNs38.polyDef_167]
      rw [hnum _ (hbasis _), h_step_32307, V.alg_hom_of_poly_lem_15, V.alg_hom_of_poly_lem_15, h_step_2180]
      exact (V.C o).alg_hom_of_poly_lem_7 _ hN'
    simp only [e]
    exact hli.map' (LinearMap.mulRight (V.X o).aux_sym_354 _)
      (LinearMap.ker_eq_bot.2 (mul_left_injective₀ (pow_ne_zero _ hδ)))
  choose aux_sym_10258 h_step_34942 using hind
  have h_step_50749 : ∀ o c u, u ∉ Set.range s.β.auxDef_11165 →
      aevalAeval ((V.C o).aux_sym_10431 c) ((V.C o).aux_sym_2797 c) ((AuxNs38.aux_sym_1845 x c u).map (mapRingHom (V.aux_sym_42 o))) *
        aux_sym_1376 (V.X o).F (V.X o).x ((V.C o).aux_sym_10431 c) ^ s.σ.wt u =
      W u o * (V.C o).aux_sym_382 c ^ (s.σ.wt u * s.σ.auxDef_1669) := by
    intro o c u hu
    have e1 : ∀ c, AuxNs38.aux_sym_4716 (fun l => V.ringHomAlgHomDef_54 o (x l)) c =
        ((V.C o).G c).map (mapRingHom (algebraMap (V.X o).F (V.X o).aux_sym_354)) := fun c => by
      rw [AuxNs38.eq_of_ring_hom_lem_14, h_step_32307, V.alg_hom_of_poly_lem_15, h_step_2180]
    have e2 : ∀ u, u ∉ Set.range s.β.auxDef_11165 → AuxNs38.polyDef_198 (fun l => V.ringHomAlgHomDef_54 o (x l)) u =
        ((N u).map (mapRingHom (V.aux_sym_42 o))).map (mapRingHom (algebraMap (V.X o).F (V.X o).aux_sym_354)) :=
      fun u hu => by rw [AuxNs38.polyDef_198, AuxNs38.eq_of_ring_hom_lem_207, ← AuxNs38.polyDef_198, hnum u hu, V.alg_hom_of_poly_lem_15]
    have h_step_44587 : AuxNs38.aux_sym_4716 (fun l => V.ringHomAlgHomDef_54 o (x l)) =
        fun c => (AuxNs38.aux_sym_4716 x c).map (mapRingHom (V.ringHomAlgHomDef_54 o)) :=
      funext fun c => AuxNs38.eq_of_ring_hom_lem_14 _ _ _
    have h_step_21217 : AuxNs38.polyDef_198 (fun l => V.ringHomAlgHomDef_54 o (x l)) =
        fun u => (AuxNs38.polyDef_198 x u).map (mapRingHom (V.ringHomAlgHomDef_54 o)) :=
      funext fun u => AuxNs38.eq_of_ring_hom_lem_207 _ _ _ _
    have hA := h_step_17478 o
    rw [← h_step_44587, ← h_step_21217] at hA
    have h_step_4409 := (h_step_20283.map (V.ringHomAlgHomDef_54 o)).aux_lem_8664 hA
    have hcs : ∀ c, s.σ.auxDef_6814 (algebraMap (V.X o).K (V.X o).L ((V.C o).aux_sym_10431 s.σ.aux_decl_918))
        (algebraMap (V.X o).K (V.X o).L ((V.C o).aux_sym_2797 s.σ.aux_decl_918))
        (AuxNs38.aux_sym_4716 (fun l => V.ringHomAlgHomDef_54 o (x l))) (AuxNs38.polyDef_198 (fun l => V.ringHomAlgHomDef_54 o (x l))) c =
        s.σ.auxDef_6814 (algebraMap (V.X o).K (V.X o).L ((V.C o).aux_sym_10431 s.σ.aux_decl_918))
        (algebraMap (V.X o).K (V.X o).L ((V.C o).aux_sym_2797 s.σ.aux_decl_918))
        (fun c => ((V.C o).G c).map (mapRingHom (algebraMap (V.X o).F (V.X o).aux_sym_354)))
        (fun u => ((N u).map (mapRingHom (V.aux_sym_42 o))).map (mapRingHom (algebraMap (V.X o).F (V.X o).aux_sym_354))) c :=
      fun c => funext fun j => by
        simp only [AuxNs38.auxDef_6814, AuxNs38.polyDef_167]
        rw [e1, e2 _ (h_step_6366 c j)]
    refine (V.C o).of_poly_alg_hom_lem_11 h_step_4409 e1 (fun c => ?_) (fun c => ?_) (e2 u hu) ((h_step_31419 u).2 o).2 c
      (by rw [AuxNs38.eq_of_ring_hom_lem_207, V.alg_hom_of_poly_lem_15])
    · simp only [AuxNs38.aux_sym_10431]
      rw [hcs]
      exact (hat o).2.1 c
    · simp only [AuxNs38.aux_sym_2797]
      rw [hcs]
      exact (hat o).2.2 c
  exact ⟨x, y, aux_sym_10258, t, W, h_step_20283, h_step_3386, h_step_34942, fun c o => by rw [h_step_32307, h_step_2180], fun o => by rw [aux_sym_8159, hπ],
    fun o i => by rw [aux_sym_1515]; rfl, aux_sym_9449, h_step_39649, h_step_16388, h_step_50749⟩

end AuxNs1083

end aux_sym_5167.aux_sym_3096
