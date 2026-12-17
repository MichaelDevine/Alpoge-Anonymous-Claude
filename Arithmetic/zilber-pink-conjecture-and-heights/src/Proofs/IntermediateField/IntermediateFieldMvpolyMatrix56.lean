import Proofs.Galois.GaloisIntermediateFieldMvpoly2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_7103.AuxStruct4
open Matrix Complex MvPolynomial aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_2281.B aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_2902.Ab aux_sym_6671.H
open aux_sym_6671.aux_sym_7103 hiding aux_sym_1701
open aux_sym_6671.aux_sym_7103.P
open aux_sym_6671.aux_sym_2902 (aux_decl_357 SL complexDef_375 auxDef_628 aux_lem_30736 aux_lem_4726 aux_sym_6933 aux_sym_6724 aux_sym_9260)
open aux_sym_6671.aux_sym_2902.MvpolyMatrixNs39 (aux_sym_7230 aux_sym_911 aux_lem_7174)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open scoped IntermediateField

theorem aux_lem_4166 (kf : aux_sym_4729.aux_sym_7103.aux_sym_2803) (g : aux_sym_4729.aux_sym_7103.auxDef_8201) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (cn : auxDef_10560) (wz : auxDef_628) (pc : aux_sym_2902.aux_sym_5976)
    (hk : aux_sym_2902.aux_sym_7685) : aux_sym_4729.aux_sym_7103.AuxNs6120 := fun F D C R k hI aux_sym_3939 => by
  obtain ⟨sd, -, zeta, -, c, k₀, z, y, w, -, hq, -, -⟩ := hI
  obtain ⟨θ, a1, aux_sym_7635, e⟩ := (kf R sd.1).2.2.2
  have aux_sym_9820 : aux_sym_2361 C θ := ⟨aux_sym_7635, e.ge (IntermediateField.subset_adjoin ℚ {z : ℂ | aux_sym_4729.aux_sym_1701 R z} zeta)⟩
  have H := (g D C c k₀ w R z θ hq aux_sym_9820 e.ge).2.2
  have B := (C.base 3 three_pos dvd_rfl).1
  have aux_sym_2730 : ∀ γ x, D.aux_sym_9256 γ x ^ k = D.aux_sym_9256 γ x ^ k₀ := by
    rcases eq_or_ne k k₀ with rfl | ne
    · exact fun _ _ => rfl
    obtain ⟨d, hd⟩ : ∃ d, ∀ γ ∈ D.aux_sym_5807 3, ∀ x ∈ D.X, D.aux_sym_9256 (aux_sym_364 D γ) x ^ (d + 1) = 1 := by
      have e : ∀ γ ∈ D.aux_sym_5807 3, ∀ x ∈ D.X, D.aux_sym_9256 (aux_sym_364 D γ) x ^ k = D.aux_sym_9256 (aux_sym_364 D γ) x ^ k₀ := fun γ a x b =>
        let ⟨i, hi⟩ := Function.ne_iff.1 (B.model.ne x b)
        mul_right_cancel₀ hi (((aux_sym_3939 i).2 γ a x b).symm.trans ((of_complex_lem_817 w i).2 γ a x b))
      rcases ne.lt_or_gt with h | h <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h <;> refine ⟨d, fun γ a x b => ?_⟩ <;>
        have := e γ a x b <;> rw [add_assoc, pow_add] at this
      · exact (mul_eq_left₀ (pow_ne_zero _ (aux_sym_8275 cn (aux_sym_298.aux_sym_9507.aux_lem_7335 a) b).1)).1 this.symm
      · exact (mul_eq_left₀ (pow_ne_zero _ (aux_sym_8275 cn (aux_sym_298.aux_sym_9507.aux_lem_7335 a) b).1)).1 this
    obtain ⟨i₀, h0⟩ : ∃ i, aux_sym_5344 C i D.y₀ ≠ 0 := Function.ne_iff.1 (B.model.ne _ aux_sym_4150)
    obtain ⟨I, hI⟩ : ∃ I, aux_sym_6671.aux_sym_2902.aux_decl_357 c (aux_sym_5344 C ∘ I) D.y₀ ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl B c _ aux_sym_4150).2
    have cs : ∀ i, ∃ a, ∀ x ∈ D.X, aux_sym_5344 C i₀ x ^ d * aux_sym_5344 C i x = a := fun i => by
      have f := aux_lem_6664 (aux_lem_8273 (of_complex_lem_817 w i₀) d) (of_complex_lem_817 w i)
      obtain ⟨P, a, b⟩ := (w.2 0 _).1 ⟨f.1, fun γ a x b => (f.2 γ a x b).trans (by
        rw [← add_one_mul, pow_mul, ← aux_sym_364, hd γ a x b, one_pow, mul_zero, pow_zero])⟩
      refine ⟨eval 0 P, fun x h => (b x h).trans ?_⟩
      rw [← zero_smul ℂ (C.θ 3 x), aux_sym_4804.aux_lem_5346 a, pow_zero, one_mul]
    choose a ha using cs
    haveI : IsEmpty (Fin c.N) := ⟨fun p => mul_ne_zero (pow_ne_zero _ (pow_ne_zero d h0)) hI ((aux_eq_lem_6319 c hc ce cn (F := aux_sym_5344 C ∘ I) aux_sym_4150
      (aux_lem_8273 (of_complex_lem_817 w i₀) d).1.1 fun _ => (of_complex_lem_817 w _).1.1).symm.trans ((aux_eq_lem_1532 c (F' := fun l _ => a (I l)) (fun l => ha _)
        aux_sym_4150).trans (det_eq_zero_of_column_eq_zero p.succ fun l => by simp)))⟩
    obtain ⟨G, -, e⟩ := aux_sym_53 c hc ce aux_sym_4150
    have e1 : D.pm D.y₀ = 0 := e.symm.trans (Matrix.ext fun i j => by simp [mul_apply])
    have e2 : (D.aux_sym_68 D.y₀)ᵀ * aux_sym_9261 D.L ℂ * 1 = 0 := aux_lem_10768 fun u v => by
      rw [← aux_sym_298.MatrixDetNs28.complex_eq_lem_137, ← aux_sym_298.MatrixDetNs28.eq_of_complex_lem_231, e1]; simp
    rw [mul_one, ((isUnit_iff_isUnit_det _).2 (aux_sym_5271 (D := D))).mul_left_eq_zero, transpose_eq_zero] at e2
    simp [AuxStruct54.aux_sym_9256, e2]
  refine ⟨θ, a1, aux_sym_7635.isAlgebraic.extendScalars Int.cast_injective, fun σ x x' x'' u v α β e a b m m' l i j => ?_⟩
  obtain ⟨β', -, l', -, U⟩ := hk D D (aux_sym_2902.auxDef_13783 C) (aux_sym_2902.auxDef_13783 C) σ α x x' x'' u v (pc D D C C) a m m'
  obtain ⟨u', m₁, aux_sym_1850⟩ := C.inv _ _ _ _ m
  have c1 : aux_sym_2902.AuxNs6696 u := (C.wf _ _ _ _ m).2.2.2.1
  have c2 : aux_sym_2902.AuxNs6696 v := (C.wf _ _ _ _ m').2.2.2.1
  have := aux_sym_2902.aux_sym_3133 (v := fun _ => 1) fun N p => aux_sym_2902.aux_lem_21845 (aux_sym_1850 N p)
  rw [aux_sym_2902.aux_eq_lem_308, aux_sym_2902.aux_lem_25729] at this
  obtain rfl : β = β' := aux_sym_2902.aux_lem_8156 (by
    rw [← mul_one (aux_sym_2902.aux_sym_7848 β), ← this, ← mul_assoc, ← (aux_sym_2902.aux_iff_lem_888 c1 c2).1 l, (aux_sym_2902.aux_iff_lem_888 c1 c2).1 l', mul_assoc, this, mul_one])
  obtain ⟨M, p, U⟩ := U 3 three_pos
  obtain ⟨s, s0, t, -⟩ := H σ u α β M e a b p (fun y y' r => (U y y' r).imp fun _ => And.left) x x' ⟨u, m, aux_sym_6933⟩
  rw [aux_sym_2730, aux_sym_2730, ← div_div, ← div_div, map_div₀]
  exact ((congrArg₂ (· / ·) (t i).2 (t j).1).trans (mul_div_mul_left _ _ s0)).symm

end aux_sym_4729.aux_sym_7103.AuxStruct4
