import Proofs.NumberField.NumberFieldMvpolyMatrixDefs5
import Proofs.MvPolynomial.MvpolyPolyRingHomEq13
import Proofs.MvPolynomial.MvpolySubmoduleIdeal3
import Proofs.Measure.MeasureIntegralFinrank2
set_option autoImplicit false

noncomputable section
open MvPolynomial

theorem aux_sym_3085.P.aux_sym_158 (aux_sym_6591 : aux_sym_3085.auxDef_12418) : aux_sym_3085.auxDef_10406 := by
  intro E I I' J _ _ _ _ _ _ e α β f C ha hb aux_sym_8036 hf hC hcov
  let γ : E → I ⊕ I' → ℂ := fun z => Sum.elim (α z) (β z)
  have hγ : ∀ z, γ z ≠ 0 := fun z h => (aux_sym_8036 z).1 (funext fun i => congrFun h (Sum.inl i))
  have hcs : AuxNs2092.K.AuxStruct5 (J := Unit) (ι := fun _ => J) Set.univ (fun _ => f) :=
    { isOpen := hf.isOpen
      conn := hf.conn
      aux_sym_5420 := fun _ => hf.aux_sym_5420
      ne := fun u hu _ => hf.ne u hu
      aux_sym_1588 := by
        obtain ⟨K, h1, h2, h3⟩ := hf.aux_sym_1588
        refine ⟨K, h1, h2, fun u hu => ?_⟩
        obtain ⟨k, hk, c, hc⟩ := h3 u hu
        exact ⟨k, hk, fun _ => ⟨c, hc⟩⟩
      aux_sym_8220 := fun u hu t ht => by
        obtain ⟨c, hc⟩ := ht ()
        exact hf.aux_sym_8220 u hu t c hc }
  obtain ⟨S₀, h_step_11691⟩ := AuxNs2092.K.AuxStruct5.mvpoly_ring_hom_iff_of_compact_lem_2 (J := Unit) (ι := fun _ => I ⊕ I') (f := fun _ => γ) hcs
    (fun _ => AuxNs2092.K.complex_of_deriv_lem_4 isOpen_univ (aux_sym_3085.P.aux_sym_5586.complex_deriv_of_norm_lem_2 ha hb).differentiableOn)
    (fun u _ _ => hγ u) ⟨C, hC, Set.subset_univ _, fun u _ => by
      obtain ⟨w, hw, c, c', h1, h2, h3⟩ := hcov u
      refine ⟨w, hw, fun _ => ⟨c, funext fun i => ?_⟩, fun _ => ⟨c', h3⟩⟩
      rcases i with i | i
      · exact congrFun h1 i
      · exact congrFun h2 i⟩
  obtain ⟨B, hB⟩ := aux_sym_6591 I I' e {P | (∃ n, P.IsHomogeneous n) ∧ ∀ z, eval (γ z) P = 0} (fun P hP => hP.1) (by
    intro y hy h0
    by_contra hy0
    have hm : AuxNs2092.K.aux_sym_7044 (J := Unit) (ι := fun _ => I ⊕ I') (RingHom.id ℂ) S₀ (fun _ => y) := by
      intro c m hm
      refine (aux_sym_3085.P.aux_sym_5586.ring_hom_complex_of_mvpoly_lem_3 m c y).trans ?_
      refine aux_sym_3085.P.aux_sym_5586.aux_eq_zero_lem_38 γ y (fun P h1 h2 => hy P ⟨h1, h2⟩) _ (fun z c' => ?_) _
      have h1 := (h_step_11691 (fun _ => γ z) (fun _ => hγ z)).2
        ⟨z, Set.mem_univ _, fun _ => ⟨1, (one_smul _ _).symm⟩⟩ (fun _ => c') m hm
      exact (aux_sym_3085.P.aux_sym_5586.ring_hom_complex_of_mvpoly_lem_3 m (fun _ => c') (γ z)).symm.trans h1
    obtain ⟨u, -, hu⟩ := (h_step_11691 (fun _ => y) (fun _ => hy0)).1 hm
    obtain ⟨c, hc⟩ := hu ()
    have hc' : y = c • γ u := hc
    have hc0 : c ≠ 0 := fun h => hy0 (by rw [hc', h, zero_smul])
    rcases h0 with h0 | h0
    · refine (aux_sym_8036 u).1 (funext fun i => ?_)
      have h1 : y (Sum.inl i) = 0 := congrFun h0 i
      have h2 : y (Sum.inl i) = c * α u i := congrFun hc' (Sum.inl i)
      exact (mul_eq_zero.1 (h2.symm.trans h1)).resolve_left hc0
    · refine (aux_sym_8036 u).2 (funext fun i => ?_)
      have h1 : y (Sum.inr i) = 0 := congrFun h0 i
      have h2 : y (Sum.inr i) = c * β u i := congrFun hc' (Sum.inr i)
      exact (mul_eq_zero.1 (h2.symm.trans h1)).resolve_left hc0)
  refine ⟨B, fun z a b s t h1 h2 => hB a b s t ?_ fun P hP => ?_⟩
  · rw [← h1]
    exact (aux_sym_8036 z).1
  · rw [← h1, ← h2]
    exact hP.2 z
