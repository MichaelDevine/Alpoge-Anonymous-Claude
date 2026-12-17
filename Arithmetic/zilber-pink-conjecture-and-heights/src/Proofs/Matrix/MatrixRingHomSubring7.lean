import Proofs.Derivation.DerivationMvpolyPolyEq40
import Proofs.NumberField.NumberFieldMvpolyMatrix121

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.aux_sym_7296
open Matrix aux_sym_6671.AuxNs6498 aux_sym_1752 Filter Topology
open aux_sym_7961 (aux_sym_6279 aux_sym_5294 AuxNs199 aux_sym_10149 aux_sym_3254 aux_decl_296 auxDef_13077 ringHomSumDef_4)
theorem of_ring_hom_lem_19 {A A' B F : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing F] {N n : ℕ} {P : aux_sym_6279 A N n} {P' : aux_sym_6279 A' N n}
    {φ : A →+* B} {φ' : A' →+* B} (ψ : B →+* F) (i : Function.Injective ψ) {d d'} {c : aux_sym_5046 N B} (u : IsUnit c)
    (e : ∀ k b, ψ (d k b) = d' k (ψ b)) (h : P.aux_sym_328 (ψ.comp φ) P' (ψ.comp φ') d' (c.map ψ)) : P.aux_sym_328 φ P' φ' d c := by
  have ad : ∀ x, (P'.ad φ' x).map ψ = P'.ad (ψ.comp φ') (ψ ∘ x) := fun x => aux_eq_lem_15678 ψ x fun i => (P'.c i).map φ'
  refine ⟨fun k => ⟨fun a => i ((e _ _).trans ((h.ext k).1 a)), fun a => i ((e _ _).trans (((h.ext k).2 a).trans (by simp [e])))⟩,
    ⟨u, fun x => Matrix.map_injective i ?_⟩, i.comp_left ?_, fun k => Matrix.map_injective i ?_, Matrix.map_injective i ?_⟩ <;>
    beta_reduce
  · rw [Matrix.map_mul, Matrix.map_mul, ad, aux_eq_lem_2050, ← h.lie.2]
    exact congrArg _ (aux_eq_lem_15678 ψ x fun i => (P.c i).map φ)
  · rw [aux_eq_lem_2050, ad, show ψ ∘ (_ - _) = ψ ∘ _ - ψ ∘ _ from funext fun _ => map_sub ψ _ _, aux_eq_lem_2050]
    exact h.aux_sym_4638
  · rw [Matrix.map_add _ (map_add ψ), Matrix.map_mul, Matrix.map_mul, aux_sym_6279.aux_sym_281, aux_eq_lem_15678,
      show (c.map (d k)).map ψ = (c.map ψ).map (d' k) from Matrix.ext fun _ _ => e _ _]
    simp only [e]
    exact h.flat k
  · rw [Matrix.map_mul, Matrix.map_mul]
    exact h.jac.trans (congrArg (· * _) (Matrix.ext fun _ _ => (e _ _).symm))

theorem aux_sym_7916 (de : auxDef_13631) (aux_sym_3994 : matrixRingHomDef_5) (cl : auxDef_13510) (co : auxDef_13077) (aux_sym_1403 : ringHomSumDef_4) : ringHomDef_51 := by
  intro D C s K W l H N A p _ v V M R _ δ a ι h M' R' _ δ' b ι' h_step_565 h'
  refine ⟨((cl p _ _ _ Fact.out δ'.aux_sym_8744).2 _ ι' h'.cp).2.2.2.2.1 _ _ a.aux_sym_7045, fun η e => ?_⟩
  have e' : ∀ r, η (ι' r) = ι (h_step_565 r) := DFunLike.congr_fun e
  obtain ⟨d', a', b'⟩ := aux_sym_363 δ' de co A
  have c' : ∀ d, aux_sym_10149 (W.P δ'.j) ((ι.comp h_step_565).comp δ'.φ) (δ'.g.map (ι.comp h_step_565)) d (∑ j, d (η (b.t j)) • fun c => η (b.A j c)) :=
    fun d => (b'.cn _ _ _).2 (Finset.sum_congr rfl fun j _ => by simp only [(h'.t j).1, (b'.aux_sym_10975 h' j).1, Function.comp_def, e']; rfl)
  have ex : ∀ x : a.R →+* v.V, (x.comp η).comp ι' = (x.comp ι).comp h_step_565 := fun x => congrArg x.comp e
  refine ⟨fun α ⟨⟨d, k⟩, m1, aux_sym_1112⟩ => ?_, fun ⟨j, g, q⟩ w => ?_⟩
  · choose m0 m1 using m1
    let φ' : W.S δ'.j →+* δ.S := ((W.π α : W.F →+* W.F).comp (W.S δ'.j).subtype).codRestrict δ.S fun x => m0 ⟨x, δ'.aux_sym_8942.le x.2⟩
    have f : (ι.comp h_step_565).comp δ'.φ = (ι.comp δ.lam).comp φ' := RingHom.ext fun x => congrArg ι (m1 ⟨x, δ'.aux_sym_8942.le x.2⟩)
    obtain ⟨⟨d₁, u₁⟩, k₁⟩ := de _ _ _ (AuxStruct249.aux_sym_4369 aux_sym_3994 A δ).2.2
    obtain ⟨r1, r2⟩ := A.hk δ.j δ'.j d α k
    let c : aux_sym_5046 s.N δ.S := of fun x y => ⟨_, (aux_sym_1112 x y).2⟩
    have u : IsUnit c := .of_mul_eq_one (of fun x y => ⟨_, (aux_sym_1112 x y).1⟩) (Matrix.map_injective δ.S.subtype_injective
      (Matrix.map_mul.trans ((mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 r1.lie.1)).trans (map_one δ.S.subtype.mapMatrix).symm)))
    have g := aux_lem_29650 ι δ.iso.1
    have g' := aux_lem_29650 (ι.comp h_step_565) δ'.iso.1
    rw [f] at g' c'
    have gi := (isUnit_iff_isUnit_det _).1 g.1
    obtain ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337⟩ := aux_sym_1403 s _ _ _ _ _ _ _ φ' d₁ c (ι.comp δ.lam) _ _ (aux_lem_27144 (ι.comp δ.φ) (A.aux_sym_4369 δ.j).2.2.1)
      (of_ring_hom_lem_19 δ.S.subtype δ.S.subtype_injective u (fun i x => (((k₁ d₁ u₁).2 _ _ _ (aux_sym_386 δ.S.subtype (W.d δ.j i)) x).trans (by
        have : ∀ j, W.d δ.j i ((W.P δ.j).t j).1 = if i = j then 1 else 0 := fun j => by
          rw [← (A.aux_sym_4369 δ.j).2.2.2.1, ((A.aux_sym_4369 δ.j).2.1.dt i j).1, apply_ite Subtype.val]; rfl
        simp [this])).symm) r1) g g'
    refine ⟨((g'.1.mul (u.map (ι.comp δ.lam).mapMatrix)).mul (isUnit_nonsing_inv_iff.2 g.1)).unit,
      fun i => aux_sym_2337 _ _ _ (h.t i).2 (c' _) ((k₁ d₁ u₁).2 _ _ _ (aux_sym_386 (ι.comp δ.lam) (a.d i))), aux_sym_9003, aux_sym_6212, fun x y E n => ?_⟩
    obtain ⟨t, rfl⟩ := (h.on x y E).1 n
    have t' : δ'.aux_sym_6738 ((x.comp η).comp ι') (aux_sym_79 α y) := fun z => (A.pull d α k y t.aux_sym_208 _ _).1
      ((congrArg (fun r => W.aux_sym_9184 y (W.π α z) (x r)) ((e' _).trans (congrArg ι (m1 z)))).mpr (t ⟨_, m0 z⟩))
    obtain ⟨c₀, s1, s2⟩ := r2 y t.aux_sym_208 (δ.aux_sym_8942.le.trans t.le) (δ'.aux_sym_8942.le.trans t'.le)
    refine ⟨_, _, n, (h'.on _ _ _).2 ⟨t', rfl⟩, ?_⟩
    rw [Nat.cast_one, one_smul, Matrix.mul_assoc, s2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ex,
      show c₀ = (c.map (ι.comp δ.lam)).map (aux_sym_5049 v x) from Matrix.ext fun i j => (s1 i j).aux_lem_361 (t (c i j))]
    have := congrArg (·.map (aux_sym_5049 v x)) (nonsing_inv_mul_cancel_right _ (δ'.g.map (ι.comp h_step_565) * c.map (ι.comp δ.lam)) gi)
    beta_reduce at this
    rw [Matrix.map_mul, Matrix.map_mul (L := δ'.g.map (ι.comp h_step_565))] at this
    exact congrArg (· * W.E δ.j y) this.symm
  · obtain ⟨j', S', h_step_34525, h_step_34906, h_step_53604, g', h_step_44966, aux_sym_8834, aux_sym_2431⟩ := δ'
    obtain rfl : j' = δ.j := j
    have t : ∀ i, η (b.t i) = a.t i := fun i => by rw [(h'.t i).1, (h.t i).1, e', q]
    have k : ∀ i, a.A i = ∑ j, a.d i (η (b.t j)) • fun c => η (b.A j c) := fun i =>
      ((co s _ _ _ _ (A.aux_sym_4369 δ.j).2.1 (aux_lem_27144 (ι.comp δ.φ) (A.aux_sym_4369 δ.j).2.2.1) _ (aux_lem_29650 ι δ.iso.1)).1 _ (h.t i).2.1).unique (h.t i).2 (by
        rw [← g, show ι.comp (δ.lam.comp _) = (ι.comp h_step_565).comp (h_step_53604.comp (Subring.inclusion h_step_34525.le)) from
          RingHom.ext fun x => congrArg ι (q x).symm]
        exact c' (a.d i))
    refine ⟨fun i => ⟨t i, fun c => by rw [k i]; simp only [t, a.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]⟩, fun i => ?_, fun c c' z => one_apply_ne fun y => (y ▸ z).false,
      fun x => by simp, fun x y E n => ⟨E, E, n, ?_, by rw [aux_eq_lem_8533]; simp [Matrix.map_one]⟩⟩
    · rw [← k, Units.val_one, one_mul, mul_one, add_eq_right]
      ext x y
      simp [one_apply, apply_ite (a.d i)]
    · obtain ⟨t, rfl⟩ := (h.on x y E).1 n
      rw [aux_lem_7875, h'.on, ex]
      exact ⟨w _ _ t, congrArg (fun g => Matrix.map g _ * _) g.symm⟩

end aux_sym_6671.aux_sym_2206.aux_sym_7296
