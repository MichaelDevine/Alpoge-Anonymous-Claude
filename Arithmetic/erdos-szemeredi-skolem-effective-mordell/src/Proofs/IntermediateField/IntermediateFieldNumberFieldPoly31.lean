module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyDefs
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace38
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq15

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace AuxStruct320

variable {s : AuxNs1294} {d : ℕ} {Ω : Type} (V : AuxStruct320 s d Ω)

abbrev auxDef_9138 (c : s.σ.Γ) : Subring (∀ o, (V.X o).K) :=
  AuxNs1696 (fun o => (V.X o).F) V.J (fun o => (V.C o).aux_sym_10431 c) fun o => (V.C o).aux_sym_2797 c

theorem aux_lem_6792 (c : s.σ.Γ) (o : Ω) : ∃ G, (V.X o).AuxNs6201 (V.e o) (V.aux_sym_7090 c) G :=
  ⟨_, (V.C o).aux_sym_4741 c⟩

theorem aux_lem_395 (o : Ω) : (V.X o).AuxStruct (V.J o) (V.e o) :=
  (V.admissible o).toAuxStruct

theorem aux_lem_28684 (c : s.σ.Γ) : ∃ G : V.AuxNs109[X][Y], G.Monic ∧
    ∀ o, (V.C o).G c = G.map (mapRingHom (AuxNs2579.aux_sym_42 o)) := by
  obtain ⟨G, hm, -, hG⟩ := poly_exists_lem_11 s.σ.two_le V.aux_lem_395 (V.aux_lem_6792 c)
  exact ⟨G, hm, fun o => ((V.C o).aux_sym_4741 c).aux_lem_11925.aux_lem_392 (hG o).aux_lem_11925⟩

theorem aux_le_lem_2010 (c c' : s.σ.Γ) : V.auxDef_9138 c ≤ V.auxDef_9138 c' := by
  obtain ⟨hx, hy⟩ := aux_mem_lem_2588 s.σ.two_le V.aux_lem_395 (V.aux_lem_6792 c') (V.aux_sym_7090 c)
  exact AuxNs1696.aux_le_lem_59 hx hy

theorem aux_sym_8037 {x y w : ∀ o, (V.X o).K} (hw : w ∈ AuxNs1696 (fun o => (V.X o).F) V.J x y)
    (Q : V.AuxNs109[X]) :
    (fun o => aeval (w o) (Q.map (AuxNs2579.aux_sym_42 o))) ∈ AuxNs1696 (fun o => (V.X o).F) V.J x y := by
  convert AuxNs1696.aux_mem_lem_1125 hw hw (Polynomial.C Q) using 1
  funext o
  rw [aux_eq_lem_9822, Polynomial.map_C, aevalAeval_C]
  rfl

theorem aux_lem_30607 : ∃ Q : V.AuxNs109[X], Q.natDegree ≤ s.β.d ∧ ∀ o, Q.map (AuxNs2579.aux_sym_42 o) = (V.C o).π :=
  AuxNs2579.aux_lem_6329 _ _ (fun o => (V.C o).monic.2) V.aux_sym_10512

theorem aux_mem_lem_27 (c : s.σ.Γ) : (fun o => (V.C o).aux_sym_382 c) ∈ V.auxDef_9138 c := by
  obtain ⟨G, -, hG⟩ := V.aux_lem_28684 c
  convert AuxNs1696.aux_lem_80 (F := fun o => (V.X o).F) (H := V.J) (x := fun o => (V.C o).aux_sym_10431 c)
    (y := fun o => (V.C o).aux_sym_2797 c) (derivative G) using 1
  funext o
  rw [aux_eq_lem_9822, AuxNs3311.aux_sym_382, hG o, derivative_map]

theorem aux_mem_lem_709 (η : s.auxDef_1933) : (fun o => (V.C o).auxDef_5747 η) ∈ V.auxDef_9138 s.σ.aux_decl_918 := by
  rcases η with c | v
  · exact (aux_mem_lem_2588 s.σ.two_le V.aux_lem_395 (V.aux_lem_6792 s.σ.aux_decl_918) (V.aux_sym_7090 c)).1
  · obtain ⟨Q, -, hQ⟩ := V.aux_lem_30607
    have hπ := V.aux_sym_8037 (AuxNs1696.aux_mem_lem_2094 (F := fun o => (V.X o).F) (H := V.J)
      (x := fun o => (V.C o).aux_sym_10431 s.σ.aux_decl_918) (y := fun o => (V.C o).aux_sym_2797 s.σ.aux_decl_918)) Q
    have ha : ∀ i, (fun o => algebraMap (V.X o).F (V.X o).K ((V.C o).a i)) ∈ V.auxDef_9138 s.σ.aux_decl_918 :=
      fun i => AuxNs1696.aux_sym_5914 (⟨_, V.aux_sym_1144 i⟩ : V.AuxNs109)
    convert AuxNs1696.aux_lem_535 (sub_mem hπ (ha v.1.2.1)) (sub_mem (ha v.1.2.2) (ha v.1.2.1)) using 1
    funext o
    simp [AuxNs3311.auxDef_5747, hQ]

theorem aux_mem_lem_1181 (η : s.auxDef_1933) : (fun o => (V.C o).auxDef_12983 η) ∈ V.auxDef_9138 s.σ.aux_decl_918 := by
  rcases η with c | v
  · exact pow_mem (V.aux_le_lem_2010 c _ (V.aux_mem_lem_27 c)) _
  · let r : aux_sym_5642 (Fin s.β.r) → V.AuxNs109 := fun q => ⟨fun o => AuxNs150.auxDef_3910 (V.C o).a q, by
      have ha := V.aux_sym_1144
      convert mul_mem (sub_mem (ha q.1) (ha q.2.1)) (AuxNs2579.aux_lem_242 (sub_mem (ha q.2.2.1) (ha q.2.2.2)))
        using 1
      funext o
      simp [AuxNs150.auxDef_3910, div_eq_mul_inv]⟩
    convert V.aux_sym_8037 (V.aux_mem_lem_709 (.inr v)) (polyDef_109 r v) using 1
    funext o
    rw [← eq_of_ring_hom_lem_299]
    rfl

theorem aux_mem_lem_604 (η : s.auxDef_1933) {k : ℕ} {f : ∀ o, (V.X o).K}
    (hf : AuxNs694 V.X V.J V.e (V.aux_sym_7090 s.σ.aux_decl_918) k f) :
    (fun o => ((V.C o).aux_sym_288 η).triv k (f o)) ∈ V.auxDef_9138 s.σ.aux_decl_918 := by
  obtain ⟨G, -, hG⟩ := V.aux_lem_28684 s.σ.aux_decl_918
  have hr := AuxNs1696.mem_of_derivation_lem_54 (G := G) (fun o => by
    rw [← hG o]; exact ((V.C o).aux_sym_4741 _).aux_lem_11925) (fun o => aux_sym_1376 (V.X o).F (V.X o).x) (V.aux_mem_lem_709 η)
  have := mul_mem (mul_mem hf.bounded (pow_mem (V.aux_mem_lem_1181 η) k)) (pow_mem (AuxNs1696.aux_lem_242 hr) k)
  convert this using 1
  funext o
  obtain ⟨h1, h2⟩ := (V.C o).aux_ne_zero_lem_1107 η
  have h0 := ((V.C o).aux_sym_4741 s.σ.aux_decl_918).aux_sym_356.2.2
  have hq := right_ne_zero_of_mul_eq_one h2
  have ht := eq_inv_of_mul_eq_one_left h2
  simp only [Frame.aux_eq_lem_15035, AuxNs3311.aux_sym_288, Pi.mul_apply, Pi.pow_apply]
  rw [ht]
  field_simp
  ring

theorem coeff_prod_mem_lem (hT : AuxStruct81) (η : s.auxDef_1933) {k m : ℕ} {b : Fin m → ∀ o, (V.X o).K}
    (hb : ∀ a, AuxNs694 V.X V.J V.e (V.aux_sym_7090 s.σ.aux_decl_918) k (b a)) (γ : Fin m → ℕ) (i : ℕ) :
    (fun o => ((((V.C o).aux_sym_2690 hT).frame η).polyTraceDef
      (∏ a, (((V.C o).aux_sym_2690 hT).frame η).triv k (b a o) ^ γ a)).coeff i) ∈
        AuxNs2579 (fun o => (V.X o).F) V.J := by
  rcases isEmpty_or_nonempty Ω with h_step_54887 | ⟨⟨h_step_41578⟩⟩
  · convert zero_mem (AuxNs2579 (fun o => (V.X o).F) V.J)
  have hu : (fun o => ∏ a, ((V.C o).aux_sym_288 η).triv k (b a o) ^ γ a) ∈ V.auxDef_9138 (s.auxDef_10157 η) := by
    refine V.aux_le_lem_2010 s.σ.aux_decl_918 _ ?_
    convert prod_mem fun a (_ : a ∈ Finset.univ) => pow_mem (V.aux_mem_lem_604 η (hb a)) (γ a) using 1
    funext o
    simp [Finset.prod_apply]
  have hreg : ∀ o, ((V.C o).aux_sym_288 η).AuxNs19 (∏ a, ((V.C o).aux_sym_288 η).triv k (b a o) ^ γ a) := fun o =>
    IsIntegral.prod _ fun a _ => (((V.C o).aux_lem_24653 hT k).isBounded η (b a o) ((hb a).mem o)).1.pow _
  obtain ⟨G, h_step_40784, hG⟩ := V.aux_lem_28684 (s.auxDef_10157 η)
  have aux_sym_8921 : G.natDegree = s.σ.auxDef_1669 := by
    rw [← h_step_40784.natDegree_map (mapRingHom (AuxNs2579.aux_sym_42 h_step_41578)), ← hG h_step_41578,
      ((V.C h_step_41578).aux_sym_4741 _).poly_eq_lem_2 s.σ.two_le]
    rfl
  have h_step_52494 : AuxNs5820 s.σ.auxDef_1669 G := ⟨by rw [← aux_sym_8921]; exact h_step_40784.coeff_natDegree, aux_sym_8921.le⟩
  have hn : 0 < s.σ.auxDef_1669 := by
    have := s.σ.two_le
    unfold AuxNs38.auxDef_1669
    omega
  have hxy : ∀ o, AuxNs2547 ((V.C o).aux_sym_10431 (s.auxDef_10157 η)) ((V.C o).aux_sym_2797 (s.auxDef_10157 η))
      (G.map (mapRingHom (AuxNs2579.aux_sym_42 o))) := fun o => by
    rw [← hG o]
    exact ((V.C o).aux_sym_4741 _).aux_lem_11925
  rcases η with c | v
  · let L : AuxNs3029 Empty V.AuxNs109 := ⟨G, Polynomial.X, 0, 1, 1, 1, Empty.elim, Empty.elim⟩
    exact coeff_mem_lem_50 (L := L) hn one_pos ⟨h_step_52494, ⟨coeff_X_one, natDegree_X_le⟩, mul_one 1⟩
      hxy (fun o => by simp [L, AuxNs3029.ringHomDef_94, AuxNs3029.aux_sym_271, AuxNs3029.aux_sym_4650, AuxNs3311.aux_sym_288,
        AuxNs3311.auxDef_5747, AuxNs1294.auxDef_10157]) hu hreg i
  · obtain ⟨Q, h_step_17269, hQ⟩ := V.aux_lem_30607
    have ha := V.aux_sym_1144
    have aux_sym_8036 : ∀ o, (V.C o).a v.1.2.2 - (V.C o).a v.1.2.1 ≠ 0 := fun o =>
      sub_ne_zero.2 ((V.C o).injective.ne (Ne.symm v.2.1))
    let L : AuxNs3029 Empty V.AuxNs109 := ⟨G, Q, ⟨_, ha v.1.2.1⟩, ⟨_, sub_mem (ha v.1.2.2) (ha v.1.2.1)⟩,
      ⟨_, AuxNs2579.aux_lem_242 (sub_mem (ha v.1.2.2) (ha v.1.2.1))⟩, 1, Empty.elim, Empty.elim⟩
    have h_step_52295 : AuxNs5820 s.β.d Q := ⟨Subtype.ext <| funext fun o => by
      simpa [coeff_map, (V.C o).monic.1] using congrArg (fun P => P.coeff s.β.d) (hQ o), h_step_17269⟩
    have hunit : L.ρ * L.fld_1836 = 1 := Subtype.ext <| funext fun o => by
      simp [L, aux_sym_8036 o]
    exact coeff_mem_lem_50 (L := L) hn s.β.d_pos ⟨h_step_52494, h_step_52295, hunit⟩
      hxy (fun o => by simp [L, AuxNs3029.ringHomDef_94, AuxNs3029.aux_sym_271, AuxNs3029.aux_sym_4650, AuxNs3311.aux_sym_288,
        AuxNs3311.auxDef_5747, AuxNs1294.auxDef_10157, hQ, div_eq_inv_mul]) hu hreg i

end AuxStruct320

end aux_sym_5167.aux_sym_3096
