import Proofs.MvPolynomial.MvpolyComplexFinset5
noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs3750
open MvPolynomial
open scoped Classical

theorem aux_lem_22662 {P : Type} [AuxNs32 P] {D : P → ℕ} (hD : AuxNs5212 D) :
    AuxNs5212 fun π => (Finset.range (D π + 1) ×ˢ Finset.range (D π + 1)).card := by
  simp only [Finset.card_product, Finset.card_range]
  exact (hD.add (AuxNs5212.const 1)).mul (hD.add (AuxNs5212.const 1))

theorem aux_lem_9109 {P : Type} [AuxNs32 P] {D : P → ℕ} (hD : AuxNs5212 D) :
    AuxNs1384 fun π => Fin (D π + 1) × Fin (D π + 1) := by
  refine ⟨fun _ => inferInstance, ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  exact (hD.add (AuxNs5212.const 1)).mul (hD.add (AuxNs5212.const 1))

theorem eval_lem_11 (hT : MvpolyMatrixDetStruct2) {Γ : AuxStruct121} {D : Γ.P → ℕ} {y a} (hD : AuxNs5212 D)
    (hy : AuxNs3301 Γ (fun _ => ℕ × ℕ) y) (ha : AuxNs3301 Γ (fun _ => Fin 2) a) :
    AuxNs3931 Γ fun π x => eval (a π x) (aux_sym_5331 (D π) (y π x)) := by
  refine AuxNs3931.congr (hT.sum (s := fun π => Finset.range (D π + 1) ×ˢ Finset.range (D π + 1))
    (φ := fun π x m => y π x m * a π x 0 ^ m.1 * a π x 1 ^ m.2) (aux_lem_22662 hD) ?_)
    (fun π x => eval_eq_lem_125 _ _ _)
  intro Γ' ρ j hj
  have hj1 : AuxNs5212 fun π => (j π).1 := (hD.comp ρ.aux_sym_939).aux_sym_224 fun π => by
    have := hj π; simp only [Finset.mem_product, Finset.mem_range] at this; omega
  have hj2 : AuxNs5212 fun π => (j π).2 := (hD.comp ρ.aux_sym_939).aux_sym_224 fun π => by
    have := hj π; simp only [Finset.mem_product, Finset.mem_range] at this; omega
  exact hT.mul (hT.mul (hy.aux_lem_373 ρ j) (hT.pow (ha.aux_lem_373 ρ fun _ => 0) hj1)) (hT.pow (ha.aux_lem_373 ρ fun _ => 1) hj2)

theorem of_complex_lem_391 (hL : MvpolyComplexAevalStruct) (hT : MvpolyMatrixDetStruct2) {Γ : AuxStruct121} {D : Γ.P → ℕ}
    {u : ∀ π, Γ.X π → Fin (D π + 1) × Fin (D π + 1) → ℂ}
    (hu : AuxNs3301 Γ (fun π => Fin (D π + 1) × Fin (D π + 1)) u) :
    AuxNs3301 Γ (fun _ => ℕ × ℕ) fun π x => ext (D π) (u π x) := by
  apply AuxNs3301.intro
  intro Γ' ρ j
  exact hT.ite (hL.pure fun π => (j π).1 ≤ D (ρ.par π) ∧ (j π).2 ≤ D (ρ.par π))
    (hu.aux_lem_373 ρ fun π => (⟨(j π).1 % (D (ρ.par π) + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
      ⟨(j π).2 % (D (ρ.par π) + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)) hT.zero

theorem aux_lem_12227 (hT : MvpolyMatrixDetStruct2) {Γ : AuxStruct121} : AuxNs3301 Γ (fun _ => Fin 2) fun _ _ _ => 0 :=
  AuxNs3301.intro fun _ _ _ => hT.zero

theorem complex_eval_ne_lem (hL : MvpolyComplexAevalStruct) (hT : MvpolyMatrixDetStruct2) {Γ : AuxStruct121} {D : Γ.P → ℕ} {y} (hD : AuxNs5212 D)
    (hy : AuxNs3301 Γ (fun _ => ℕ × ℕ) y) :
    AuxNs111 Γ fun π x => ∃ t : Fin 2 → ℂ, eval t (aux_sym_5331 (D π) (y π x)) ≠ eval 0 (aux_sym_5331 (D π) (y π x)) := by
  refine hL.complex_fld_20 fun Γ' ρ a ha => ?_
  exact hT.ne (eval_lem_11 hT (hD.comp ρ.aux_sym_939) (hy.pull ρ) ha) (eval_lem_11 hT (hD.comp ρ.aux_sym_939) (hy.pull ρ) (aux_lem_12227 hT))

theorem mvpoly_le_lem_337 (hL : MvpolyComplexAevalStruct) (hT : MvpolyMatrixDetStruct2) {Γ : AuxStruct121} {D : Γ.P → ℕ} {y} (hD : AuxNs5212 D)
    (hy : AuxNs3301 Γ (fun _ => ℕ × ℕ) y) : AuxNs111 Γ fun π x => (aux_sym_5331 (D π) (y π x)).totalDegree ≤ D π := by
  refine AuxNs111.congr (hL.fld_1068 (R := fun π x w => D π < (w.1 : ℕ) + w.2 → y π x ((w.1 : ℕ), (w.2 : ℕ)) = 0)
    (aux_lem_9109 hD) fun Γ' ρ j => hL.imp
    (hL.pure fun π => D (ρ.par π) < ((j π).1 : ℕ) + (j π).2)
    (hT.eq (hy.aux_lem_373 ρ fun π => (((j π).1 : ℕ), ((j π).2 : ℕ))) hT.zero)) fun π x => ?_
  rw [mvpoly_iff_of_complex_lem, Prod.forall]

theorem mvpoly_le_lem_171 (hL : MvpolyComplexAevalStruct) (hT : MvpolyMatrixDetStruct2) {Γ : AuxStruct121} {D : Γ.P → ℕ} {y} (hD : AuxNs5212 D)
    (hy : AuxNs3301 Γ (fun _ => ℕ × ℕ) y) :
    AuxNs111 Γ fun π x => Irreducible (aux_sym_5331 (D π) (y π x)) ∧ (aux_sym_5331 (D π) (y π x)).totalDegree ≤ D π := by
  have hfac : AuxNs111 Γ fun π x => ∃ u v : Fin (D π + 1) × Fin (D π + 1) → ℂ,
      (∃ t, eval t (aux_sym_5331 (D π) (ext (D π) u)) ≠ eval 0 (aux_sym_5331 (D π) (ext (D π) u))) ∧
      (∃ t, eval t (aux_sym_5331 (D π) (ext (D π) v)) ≠ eval 0 (aux_sym_5331 (D π) (ext (D π) v))) ∧
      ∀ t, eval t (aux_sym_5331 (D π) (y π x)) = eval t (aux_sym_5331 (D π) (ext (D π) u)) * eval t (aux_sym_5331 (D π) (ext (D π) v)) := by
    refine hL.complex_fld_20 fun Γ' ρ u hu => ?_
    refine hL.complex_fld_20 fun Γ'' ρ' v aux_sym_6589 => ?_
    have hD' := (hD.comp ρ.aux_sym_939).comp ρ'.aux_sym_939
    have hu' := of_complex_lem_391 hL hT (hu.pull ρ')
    have hv' := of_complex_lem_391 hL hT aux_sym_6589
    have hy' := (hy.pull ρ).pull ρ'
    refine hL.and (complex_eval_ne_lem hL hT hD' hu') (hL.and (complex_eval_ne_lem hL hT hD' hv') ?_)
    refine hL.complex_fld_5 fun h_step_32897 h_step_5723 t ht => ?_
    have h_step_24322 := hD'.comp h_step_5723.aux_sym_939
    exact hT.eq (eval_lem_11 hT h_step_24322 (hy'.pull h_step_5723) ht)
      (hT.mul (eval_lem_11 hT h_step_24322 (hu'.pull h_step_5723) ht) (eval_lem_11 hT h_step_24322 (hv'.pull h_step_5723) ht))
  refine AuxNs111.congr (hL.and (mvpoly_le_lem_337 hL hT hD hy) (hL.and (complex_eval_ne_lem hL hT hD hy) (hL.not hfac)))
    fun π x => ?_
  constructor
  · rintro ⟨hi, hd⟩; exact ⟨hd, (aux_sym_6406 hd).1 hi⟩
  · rintro ⟨hd, hi⟩; exact ⟨(aux_sym_6406 hd).2 hi, hd⟩

end aux_sym_5167.aux_sym_7037.AuxNs3750
