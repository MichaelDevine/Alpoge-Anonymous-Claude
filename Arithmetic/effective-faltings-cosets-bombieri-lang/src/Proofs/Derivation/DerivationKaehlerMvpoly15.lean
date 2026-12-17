module
public import Proofs.Derivation.DerivationMvpolySubmodule13

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5208
open MvPolynomial TrivSqZeroExt

section Thickening
variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

scoped instance : Module Aᵐᵒᵖ Ω[A⁄k] := Module.compHom _ (RingEquiv.toOpposite A).symm.toRingHom

scoped instance : IsCentralScalar A Ω[A⁄k] := ⟨fun _ _ => rfl⟩

scoped instance : SMulCommClass A Aᵐᵒᵖ Ω[A⁄k] := ⟨fun a b m => smul_comm a b.unop m⟩

scoped instance : IsScalarTower k Aᵐᵒᵖ Ω[A⁄k] := ⟨fun c a m => smul_assoc c a.unop m⟩

def kaehlerAlgHomDef : A →ₐ[k] TrivSqZeroExt A Ω[A⁄k] where
  toFun t := inl t + inr (KaehlerDifferential.D k A t)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [add_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_add_add_comm]
  commutes' c := by ext <;> simp [algebraMap_eq_inl']

theorem kaehler_eq_lem_5 (t : A) : kaehlerAlgHomDef (k := k) t = inl t + inr (KaehlerDifferential.D k A t) := rfl

variable {R : Type} [CommRing R] [Algebra k R] (φ : A →ₐ[k] DualNumber R)

abbrev auxDef_3742 : Algebra A R := ((fstHom k R R).comp φ).toRingHom.toAlgebra

def auxDef_413 : letI := auxDef_3742 φ; Derivation k A R :=
  letI := auxDef_3742 φ
  Derivation.mk' { toFun := fun t => (φ t).snd
                   map_add' := fun a b => by rw [map_add, snd_add]
                   map_smul' := fun c a => by rw [map_smul, snd_smul]; rfl }
    fun a b => by
      change (φ (a * b)).snd = (φ a).fst * (φ b).snd + (φ b).fst * (φ a).snd
      rw [map_mul, snd_mul]; simp [mul_comm]

def derivationAlgHomDef_7 : Ω[A⁄k] →+ R :=
  letI := auxDef_3742 φ
  haveI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k R c = (φ (algebraMap k A c)).fst
    rw [AlgHom.commutes, algebraMap_eq_inl', fst_inl]
  (Derivation.liftKaehlerDifferential (auxDef_413 φ)).toAddMonoidHom

theorem kaehler_eq_lem_8 (t : A) : derivationAlgHomDef_7 φ (KaehlerDifferential.D k A t) = (φ t).snd := by
  letI := auxDef_3742 φ
  haveI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k R c = (φ (algebraMap k A c)).fst
    rw [AlgHom.commutes, algebraMap_eq_inl', fst_inl]
  exact Derivation.liftKaehlerDifferential_comp_D (auxDef_413 φ) t

theorem aux_eq_lem_6129 (a : A) (w : Ω[A⁄k]) : derivationAlgHomDef_7 φ (a • w) = (φ a).fst * derivationAlgHomDef_7 φ w := by
  letI := auxDef_3742 φ
  haveI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k R c = (φ (algebraMap k A c)).fst
    rw [AlgHom.commutes, algebraMap_eq_inl', fst_inl]
  exact (Derivation.liftKaehlerDifferential (auxDef_413 φ)).map_smul a w

def algHomDef_60 : TrivSqZeroExt A Ω[A⁄k] →ₐ[k] DualNumber R where
  toFun w := inl (φ w.fst).fst + inr (derivationAlgHomDef_7 φ w.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [aux_eq_lem_6129] <;> ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_add_add_comm]
  commutes' c := by ext <;> simp [algebraMap_eq_inl']

theorem aux_eq_lem_7334 (t : A) : algHomDef_60 φ (kaehlerAlgHomDef t) = φ t := by
  ext <;> simp [algHomDef_60, kaehler_eq_lem_5, kaehler_eq_lem_8]

theorem aux_eq_lem_12907 (t : A) : algHomDef_60 φ (inl t) = inl (φ t).fst := by
  ext <;> simp [algHomDef_60]

theorem kaehler_submodule_mem_lem_2 {n : Type} (u : n → A) (hu : ∀ t, t ∈ Algebra.adjoin k (Set.range u)) (w : Ω[A⁄k]) :
    w ∈ Submodule.span A (Set.range fun l => KaehlerDifferential.D k A (u l)) := by
  have key : ∀ t : A, KaehlerDifferential.D k A t ∈
      Submodule.span A (Set.range fun l => KaehlerDifferential.D k A (u l)) := by
    intro t
    induction hu t using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact Submodule.subset_span ⟨l, rfl⟩
    | algebraMap c => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [Derivation.leibniz]; exact add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)
  have h : Submodule.span A (Set.range (KaehlerDifferential.D k A)) ≤
      Submodule.span A (Set.range fun l => KaehlerDifferential.D k A (u l)) :=
    Submodule.span_le.2 (by rintro _ ⟨t, rfl⟩; exact key t)
  rw [KaehlerDifferential.span_range_derivation] at h
  exact h Submodule.mem_top

end Thickening

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : AuxNs3260 ρ)

theorem aux_lem_10226 {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.aux_sym_6738 (0 : T.aux_sym_3628 k) o e) {b : Fin (r + 1)}
    (hb : T.AuxStruct170 b) :
    ∃ c : Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k,
      ∀ (R : Type) [CommRing R] [Algebra k R] (x y : Fin (r + 1) → R) (P Q : T.aux_sym_3628 (DualNumber R)),
        T.aux_sym_6738 P b (fun l => inl (x l) + inr (y l)) → T.aux_sym_6738 Q b (fun l => inl (x l)) →
        T.aux_sym_6738 (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (∑ l, aeval x (c a l) * y l) := by
  classical
  let J : Ideal (MvPolynomial (Fin (r + 1)) k) := Ideal.span (insert (X b - 1) (Set.range ρ))
  let A := MvPolynomial (Fin (r + 1)) k ⧸ J
  let u : Fin (r + 1) → A := fun l => Ideal.Quotient.mk J (X l)
  have aux_sym_1068 : ∀ p, aeval u p = Ideal.Quotient.mk J p := fun p => by
    have h := aeval_eq_of_mvpoly_alg_hom_lem_21 (Ideal.Quotient.mkₐ k J) X p
    rw [aeval_X_left_apply] at h
    exact h
  have aux_sym_1520 : u b = 1 := by
    show Ideal.Quotient.mk J (X b) = 1
    rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have h_step_41171 : ∀ i, aeval u (ρ i) = 0 := fun i => by
    rw [aux_sym_1068, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hadj : ∀ t : A, t ∈ Algebra.adjoin k (Set.range u) := by
    intro t
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective t
    induction p using MvPolynomial.induction_on with
    | C c => exact Subalgebra.algebraMap_mem _ c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  obtain ⟨aux_sym_2591, h_step_32599⟩ := T.aux_sym_4273 hb aux_sym_1520 h_step_41171
  let Z := T.map kaehlerAlgHomDef aux_sym_2591 - T.map (inlAlgHom k A Ω[A⁄k]) aux_sym_2591
  have h_step_1054 : T.map (fstHom k A Ω[A⁄k]) Z = 0 := by
    rw [map_sub, eq_of_alg_hom_lem_116 T _ _ (AlgHom.id k A) (fun t => by simp [kaehler_eq_lem_5]),
      eq_of_alg_hom_lem_116 T _ _ (AlgHom.id k A) (fun t => rfl), sub_self]
  obtain ⟨z, hz⟩ := exists_of_alg_hom_lem_10 T (fstHom k A Ω[A⁄k]) (fun t => ⟨inl t, rfl⟩)
    (fun s hs => aux_lem_8716 hs) Z ⟨_, by rw [h_step_1054]; exact alg_hom_lem_40 T h0 A⟩
  have h_step_18921 : ∀ a, (z a).fst = algebraMap k A (e a) := fun a =>
    congrFun (aux_eq_lem_8230 T (T.aux_sym_8828 _ hz) (by rw [h_step_1054]; exact alg_hom_lem_40 T h0 A)) a
  choose c' hc' using fun a => (Submodule.mem_span_range_iff_exists_fun A).1 (kaehler_submodule_mem_lem_2 u hadj (z a).snd)
  choose c hc using fun a l => Ideal.Quotient.mk_surjective (c' a l)
  refine ⟨c, fun R _ _ x y P Q hP hQ => ?_⟩
  have aux_sym_5181 : J ≤ RingHom.ker (aeval fun l => inl (x l) + inr (y l) : MvPolynomial (Fin (r + 1)) k →ₐ[k] _) := by
    rw [Ideal.span_le]
    rintro p (rfl | ⟨i, rfl⟩)
    · have h1 := (T.aux_sym_4737 hP).1
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_X, map_one] at h1 ⊢
      rw [h1, sub_self]
    · exact (T.aux_sym_4737 hP).2 i
  let φ : A →ₐ[k] DualNumber R :=
    Ideal.Quotient.liftₐ J (aeval fun l => inl (x l) + inr (y l)) fun p hp => aux_sym_5181 hp
  have hφ : ∀ p, φ (Ideal.Quotient.mk J p) = aeval (fun l => inl (x l) + inr (y l)) p := fun p => rfl
  have hfst : ∀ p, (aeval (fun l => (inl (x l) + inr (y l) : DualNumber R)) p).fst = aeval x p := fun p => by
    have h := aeval_eq_of_mvpoly_alg_hom_lem_21 (fstHom k R R) (fun l => inl (x l) + inr (y l)) p
    have hx : (fun l => fstHom k R R (inl (x l) + inr (y l))) = x := funext fun l => by simp
    rw [hx] at h
    exact h.symm
  have h_step_34380 : T.map φ aux_sym_2591 = P :=
    aux_eq_lem_11290 T (T.aux_sym_8828 φ h_step_32599) hP (funext fun l => by show φ (Ideal.Quotient.mk J (X l)) = _; rw [hφ, aeval_X])
  have h_step_45871 : T.map ((inlAlgHom k R R).comp ((fstHom k R R).comp φ)) aux_sym_2591 = Q :=
    aux_eq_lem_11290 T (T.aux_sym_8828 _ h_step_32599) hQ (funext fun l => by
      show inl (φ (Ideal.Quotient.mk J (X l))).fst = _; rw [hφ, aeval_X]; simp)
  have hPQ : T.map (algHomDef_60 φ) Z = P - Q := by
    rw [map_sub, eq_of_alg_hom_lem_116 T _ _ φ (aux_eq_lem_7334 φ),
      eq_of_alg_hom_lem_116 T _ _ ((inlAlgHom k R R).comp ((fstHom k R R).comp φ)) (fun t => aux_eq_lem_12907 φ t),
      h_step_34380, h_step_45871]
  refine hPQ ▸ aux_lem_19846 T (T.aux_sym_8828 _ hz) (funext fun a => ?_)
  have hza : z a = inl (algebraMap k A (e a)) + inr (∑ l, c' a l • KaehlerDifferential.D k A (u l)) := by
    ext
    · simp [h_step_18921]
    · simp [hc']
  rw [hza]
  ext
  · simp [algHomDef_60, AlgHom.commutes, algebraMap_eq_inl']
  · simp only [algHomDef_60, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, snd_add, snd_inl,
      snd_inr, zero_add, map_sum, aux_eq_lem_6129, kaehler_eq_lem_8]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hc a l, hφ, hfst]
    show _ * (φ (Ideal.Quotient.mk J (X l))).snd = _
    rw [hφ, aeval_X]
    simp

end AuxNs3019.AuxNs3294.AuxNs5208
