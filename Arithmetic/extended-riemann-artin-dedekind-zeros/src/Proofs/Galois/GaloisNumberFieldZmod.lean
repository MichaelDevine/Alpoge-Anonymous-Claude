module
public import Proofs.Measure.MeasureGaloisNumberField204

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs724.GaloisNumberFieldNs57

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_17721 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {X : aux_sym_1797 → Γ} (hX : AuxNs2909 X) (e : Γ ≃ Δ) :
    AuxNs2909 fun o => e (X o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hX
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (X o) = c) = fun o => X o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

theorem aux_eq_lem_7454 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} (x : aux_sym_8728 D q)
    (j : D) : b.repr (aux_sym_9833.Field.aux_sym_1850 b x) j = ((x j).val : ℤ) := by
  rw [aux_sym_9833.Field.aux_sym_1850, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem zmod_eq_lem_246 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} (M : ℕ)
    (x : aux_sym_8728 D q) : zmodDef_268 b M (aux_sym_9833.Field.aux_sym_1850 b x) = fun j => ((x j).val : ZMod M) := by
  funext j
  simp only [zmodDef_268, aux_eq_lem_7454 b, Int.cast_natCast]

theorem zmod_injective_of_coprime_lem {N Q : ℕ} [NeZero (N * Q)] (h_step_3798 : N.Coprime Q) :
    Function.Injective fun x : ZMod (N * Q) => (((x.val : ZMod Q)), ((x.val : ZMod N))) := by
  intro x y hxy
  simp only [Prod.mk.injEq] at hxy
  rw [ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff] at hxy
  have h : x.val ≡ y.val [MOD N * Q] := (Nat.modEq_and_modEq_iff_modEq_mul h_step_3798).1 ⟨hxy.2, hxy.1⟩
  apply ZMod.val_injective
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

theorem of_coprime_lem_3 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] {q' : ℕ} [NeZero q']
    (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q') (hU : AuxNs2909 fun o b => aux_sym_7894 b o) (r N : ℕ) [NeZero N]
    (hq : q' = N * E.P ^ r) (hN : N.Coprime E.P) :
    AuxNs2909 fun o => ((fun b => E.aux_sym_81 r (aux_sym_7894 b) o), fun b => zmodDef_268 (E.w.aux_decl_33 1) N (E.w.algHomDef_175 1 (aux_sym_7894 b) o)) := by
  subst hq
  have h_step_3798 : N.Coprime (E.P ^ r) := Nat.Coprime.pow_right r hN
  let f : (ι → aux_sym_8728 E.w.D (N * E.P ^ r)) → (ι → aux_sym_8728 E.w.D (E.P ^ r)) × (ι → aux_sym_8728 E.w.D N) :=
    fun x => (fun b j => ((x b j).val : ZMod (E.P ^ r)), fun b j => ((x b j).val : ZMod N))
  have hinj : Function.Injective f := by
    intro x y hxy
    simp only [f, Prod.mk.injEq] at hxy
    funext b j
    exact zmod_injective_of_coprime_lem h_step_3798 (Prod.ext (congrFun (congrFun hxy.1 b) j) (congrFun (congrFun hxy.2 b) j))
  have hcard : Fintype.card (ι → aux_sym_8728 E.w.D (N * E.P ^ r)) =
      Fintype.card ((ι → aux_sym_8728 E.w.D (E.P ^ r)) × (ι → aux_sym_8728 E.w.D N)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ]
    rw [← mul_pow, ← mul_pow, mul_comm (E.P ^ r) N]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩)
  have h := aux_lem_17721 hU e
  convert h using 2 with o
  simp only [e, Equiv.ofBijective_apply, f, AuxNs3964.aux_sym_81, zmod_eq_lem_246]
