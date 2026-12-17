import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace33

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.Field
open AuxNs3968 AuxNs3968.AuxNs204

theorem aux_lem_17112 : numberFieldLaurentSubalgebraDef := by
  intro F _ _ m A h H n η a b hp ⟨i₀, h₀⟩ hm hi hb
  have : Nonempty (Fin n) := ⟨i₀⟩
  have key : ∀ v : AbsoluteValue F ℝ, ∃ i, (η i).coeff 0 ≠ 0 ∧ ⨆ i, v ((η i).coeff 0) = v ((η i).coeff 0) := fun v => by
    obtain ⟨i, e⟩ := exists_eq_ciSup_of_finite (f := fun i => v ((η i).coeff 0))
    exact ⟨i, v.pos_iff.1 ((v.pos h₀).trans_le (e ▸ Finite.le_ciSup (fun i => v ((η i).coeff 0)) i₀)), e.symm⟩
  choose i ne sup using key
  have smul : ∀ (c : F) j, IsPluriform2 m A (c • η j) := fun c j => ⟨fun k hk => by simp [(hp j).1 k hk], by
    rw [laurent_alg_hom_eq_lem_5]; exact Submodule.smul_mem _ (algebraMap F A c) (hp j).2⟩
  have hf : {v : FinitePlace F | v ((η (i v.1)).coeff 0) ≠ 1}.Finite :=
    (Set.finite_iUnion fun j : {j // (η j).coeff 0 ≠ 0} => FinitePlace.hasFiniteMulSupport j.2).subset
      fun v aux_sym_6589 => Set.mem_iUnion.2 ⟨⟨_, ne _⟩, aux_sym_6589⟩
  have aux_sym_6360 : ∀ {f : FinitePlace F → ℝ}, {v | f v ≠ 1}.Finite → (fun v => Real.log (f v)).HasFiniteSupport :=
    fun hf => hf.subset fun v aux_sym_6589 e => aux_sym_6589 (by simp [e])
  have aux_sym_6129 : ∀ (v : InfinitePlace F) {x : F}, x ≠ 0 → 0 < v x := fun v _ => v.1.pos
  have aux_sym_6313 : ∀ (v : FinitePlace F) {x : F}, x ≠ 0 → 0 < v x := fun v _ => v.1.pos
  refine le_of_eq_of_le ?_ (H (fun v => (a v : F) • η (i v.1)) (fun v => (b v : F) • η (i v.1))
    (fun v => ⟨smul _ _, by simp [ne], fun σ e => e ▸ hm _ σ⟩) (fun v => ⟨smul _ _, by simp [ne], hi _ v⟩)
    ((hf.union hb).subset fun v aux_sym_6589 => by by_contra e; simp_all))
  have e₁ : ∀ v : InfinitePlace F, ⨆ i, v ((η i).coeff 0) = v ((η (i v.1)).coeff 0) := fun v => sup v.1
  have e₂ : ∀ v : FinitePlace F, ⨆ i, v ((η i).coeff 0) = v ((η (i v.1)).coeff 0) := fun v => sup v.1
  rw [Height.logHeight_eq_log_mulHeight, mulHeight_eq (Function.ne_iff.2 ⟨i₀, h₀⟩)]
  simp only [e₁, e₂, HahnSeries.coeff_smul, smul_eq_mul, map_mul]
  rw [Real.log_mul (Finset.prod_pos fun v _ => pow_pos (aux_sym_6129 v (ne _)) _).ne'
    (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun v => aux_sym_6313 v (ne _)).ne',
    Real.log_prod fun v _ => (pow_pos (aux_sym_6129 v (ne _)) _).ne', Real.log_finprod fun v => aux_sym_6313 v (ne _)]
  simp only [fun v => Real.log_mul (aux_sym_6129 v (a v).ne_zero).ne' (aux_sym_6129 v (ne v.1)).ne',
    fun v => Real.log_mul (aux_sym_6313 v (b v).ne_zero).ne' (aux_sym_6313 v (ne v.1)).ne', Real.log_pow, mul_add, Finset.sum_add_distrib]
  rw [finsum_add_distrib (aux_sym_6360 hb) (aux_sym_6360 hf)]
  ring

end aux_sym_5167.aux_sym_7962.Field
