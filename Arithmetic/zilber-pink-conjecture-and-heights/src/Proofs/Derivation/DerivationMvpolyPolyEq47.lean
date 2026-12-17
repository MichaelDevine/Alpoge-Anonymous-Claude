import Proofs.Polynomial.PolyIdealLocalRingEqZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.R
open aux_sym_6390.E IsLocalRing Polynomial
open Ideal.Quotient (mk mk_surjective)

variable {p n : ℕ} {R S B : Type} [CommRing R] [CommRing S] [CommRing B] {t : Fin n → R} {ι : R →+* S} {d : Fin n → Derivation ℤ S S}
theorem aux_sym_3561 (h : aux_sym_10607 t) (i : AuxNs199 p ι) (hd : aux_sym_574 d (ι ∘ t)) (b : IsHausdorff (I p B) B) {θ : S →+* B} {δ : S →+ B} (l : aux_sym_1288 θ δ) (a : S) :
    δ a = ∑ j, δ (ι (t j)) * θ (d j a) := by
  let D : S →+ B := δ - .mk' (fun a => ∑ j, δ (ι (t j)) * θ (d j a)) (by simp [mul_add, Finset.sum_add_distrib])
  obtain ⟨d0, h0⟩ := (aux_sym_1508 n R t h).1
  refine sub_eq_zero.1 (aux_sym_7754 i.1 b pm D (fun z => (aux_decl_49 h h0 (φ := θ.comp ι) (δ := D.comp ι.toAddMonoidHom) (fun x y => ?_) z).trans ?_) a)
  · simp [D, l _ _, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_sub, mul_comm, mul_left_comm]; ring
  · simp [D, show ∀ i j, d i (ι (t j)) = _ from hd, apply_ite θ]
theorem eq_zero_of_derivation_lem_61 (c : aux_sym_1951 p S) (δ : Derivation ℤ S S) {q : ℕ} {τ : S} (a : p ∣ q) (e : τ ^ q = τ) : δ τ = 0 := by
  obtain ⟨k, rfl⟩ := a
  have := δ.leibniz_pow τ (p * k)
  rw [e] at this
  exact (aux_sym_303 c (x := 1 - (p * k) • τ ^ (p * k - 1)) (by simp [aux_decl_421 (pm (A := S))])).mul_right_eq_zero.1 (by
    simp at this ⊢; linear_combination this)
theorem aux_sym_7755 {V : ValuationSubring ℂ} (hp : p.Prime) (aux_sym_6589 : V.valuation p < 1) (v : aux_sym_1951 p V) (g : AuxStruct114 p t) (c : aux_sym_6279 p S) (i : AuxNs199 p ι)
    (hd : aux_sym_574 d (ι ∘ t)) (x : S →+* V) {s : S} (s1 : ∀ j, d j s = 0) (s2 : residue V (x s) = 0) : (p : S) ∣ s := by_contra fun z => by
  obtain ⟨h, -, _⟩ := g
  have := aux_sym_9991 i
  have := aux_lem_4304 (V := V)
  have := aux_lem_30136 hp
  let := Ideal.Quotient.field (I p ℤ)
  obtain ⟨f, f1, w, f2⟩ := aux_sym_299 (eval_iff_lem_8.1 (show aux_sym_9612 p (ev (ι ∘ t)) from aux_lem_29786 ι t ▸ (aux_lem_14480 h).comp i.aux_sym_4369)) (mt aux_lem_436.1 z)
  obtain ⟨a, ha⟩ := aux_sym_111 (mk (I p ℤ)) mk_surjective (Int.castRingHom (ResidueField V)) fun r q => zero_dvd_iff.1 (aux_sym_8905 aux_sym_6589 ▸ aux_sym_3308 _ (aux_lem_436.1 q))
  refine f1 (MvPolynomial.map_injective a a.injective (MvPolynomial.funext fun u => ?_ : f.map a = MvPolynomial.map a 0) ▸ map_zero _)
  obtain ⟨f, rfl⟩ := MvPolynomial.map_surjective _ (mk_surjective (I := I p ℤ)) f
  obtain ⟨w, rfl⟩ := mk_surjective w
  obtain ⟨w', e⟩ := aux_iff_lem_164.1 ((aux_lem_13577 f).symm.trans f2)
  choose u' hu using fun j => residue_surjective (u j)
  let P : Fin n → V[X] := fun j => C (x (ι (t j))) + C (u' j - x (ι (t j))) * X
  have k : aux_sym_1951 p (PowerSeries V) := aux_lem_12587 (.refl _) v
  obtain ⟨θ, t1, t2⟩ := power_series_ring_hom_eq_lem_6 h (coeToPowerSeries.ringHom.comp (ev P)) (x.comp ι) (eq_of_mvpoly_ring_hom_lem_14 (by simp [P]))
  obtain ⟨θ, rfl, -⟩ := aux_sym_383 c.1 i k pm θ
  have : θ s = .C (x s) := PowerSeries.derivative.ext ((aux_sym_3561 h i hd k.toIsHausdorff (θ := θ) (δ := (PowerSeries.derivative (R := V)).toAddMonoidHom.comp
    θ.toAddMonoidHom) (fun a b => by simp [mul_comm]) s).trans (by simp [s1]))
    (DFunLike.congr_fun (aux_sym_9549 i.1 v.toIsHausdorff pm (g := PowerSeries.constantCoeff.comp θ) (RingHom.ext t1)) s)
  have e := congrArg (PowerSeries.map (residue V) ∘ θ) (eq_add_of_sub_eq e)
  simp only [Function.comp_apply, map_add, map_mul, this, PowerSeries.map_C, s2, map_natCast, map_zero, zero_mul, add_zero] at e
  rw [← map_natCast PowerSeries.C, aux_sym_8905 aux_sym_6589, map_zero, zero_mul, ← ev, ← aux_lem_29786, show θ ((ι.comp (ev t)) f) = _ from DFunLike.congr_fun t2 f] at e
  rw [MvPolynomial.map_map, ha, MvPolynomial.eval_map, map_zero, map_zero]
  exact (DFunLike.congr_fun (eq_of_mvpoly_ring_hom_lem_14 (g := ev u) (g' := (evalRingHom 1).comp ((mapRingHom (residue V)).comp (ev P))) (by simp [P, hu])) f).trans
    ((congrArg (eval 1) (coe_eq_zero_iff.1 (polynomial_map_coe.trans e))).trans eval_zero)
theorem aux_sym_2215 : idealRingHomSubringDef := fun p V n R _ t hp aux_sym_6589 v g S A _ _ ι d W j c hd a _ hW => by
  obtain ⟨c, i⟩ := aux_iff_lem_1207.1 c
  have := g.2.2
  have := aux_sym_9991 i
  refine ⟨fun ζ => ?_, fun x x' e r l => (of_ring_hom_lem_79 hp g c i).1 V (x.comp (Subring.subtype _)) (x'.comp (Subring.subtype _)) v.toIsHausdorff
    (fun q τ b u => ?_) ⟨r, l⟩⟩
  swap
  · replace u : τ.1 ^ q = τ := congrArg Subtype.val u
    have w := fun x => hW x τ fun _ => eq_zero_of_derivation_lem_61 c.2 _ b u
    have k : ∀ x : S →+* V, (⟨_, w x⟩ : W) ^ q = ⟨_, w x⟩ := fun x => Subtype.ext ((map_pow x _ q).symm.trans (congrArg x u))
    exact congrArg Subtype.val (eq_of_ring_hom_lem_56 b (k x) (k x') ((mk (I p A)).comp j) (aux_decl_421 pm) (congrArg (mk _) (e τ τ.2 _ _ rfl rfl)))
  let K : Subring S :=
    { carrier := {r | ∀ i, d i r = 0}, mul_mem' a b i := by simp [a i, b i], one_mem' i := by simp, add_mem' a b i := by simp [a i, b i]
      zero_mem' i := by simp, neg_mem' a i := by simp [a i] }
  obtain ⟨x, -, -, N, l, e⟩ := aux_sym_4985 hp aux_sym_6589 g (r := 1) (mt aux_lem_436.2 one_ne_zero)
  obtain ⟨x, rfl, -⟩ := aux_sym_383 c.1 i v pm x
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_sym_6199 hp (aux_lem_29786 ι t ▸ (aux_lem_14480 g.1).comp i.aux_sym_4369) c K
    (fun r m i => c.1.1.mul_left_eq_zero_iff.1 (by simpa using m i))
    (fun r m => ⟨_, (aux_decl_332 l).isPrimitive, aux_sym_7755 hp aux_sym_6589 v g c i hd x (fun i => by simp [show d i r = 0 from m i]) (by
      obtain ⟨z, w, rfl⟩ := i.1 r
      simpa [aux_sym_8905 aux_sym_6589, sub_eq_zero] using e z)⟩) fun q τ b _ u _ => eq_zero_of_derivation_lem_61 c.2 _ b u
  let J (y : S →+* V) : K →+* A := j.comp ((y.comp K.subtype).codRestrict W fun r => hW y r r.2)
  obtain ⟨m, f⟩ := aux_sym_5555 _ ((mk (I p A)).comp (J x)) (((mk _).comp ζ).comp K.subtype) (aux_decl_421 pm)
  have := Fact.mk hp
  have := (CharP.charP_iff_prime_eq_zero hp).2 (aux_decl_421 (pm (A := S)))
  obtain ⟨Φ, b, -⟩ := aux_sym_3519 g.1 (mk (I p S)) mk_surjective ((I p S).mk_ker.symm ▸ c.2) (ev fun i => ι (t i) ^ p ^ m)
    (((iterateFrobenius _ p m).comp (mk _)).comp ι) (eq_of_mvpoly_ring_hom_lem_14 (by simp [iterateFrobenius_def]))
  obtain ⟨Φ, rfl, -⟩ := aux_sym_383 c.1 i c.2 pm Φ
  replace b := DFunLike.congr_fun (aux_sym_9549 i.1 (IsHausdorff.bot _) (aux_decl_421 pm) (g := (mk _).comp Φ) (RingHom.ext b))
  refine ⟨x.comp Φ, fun r m => ⟨_, rfl, aux_sym_5336 A (ζ.comp K.subtype) (J (x.comp Φ)) a.toIsHausdorff (fun q τ s u => aux_eq_lem_13401 a s
    (by rw [← map_pow, u]) (by rw [← map_pow, u]) ((f τ).trans ?_)) ⟨r, m⟩⟩⟩
  replace u : τ.1 ^ q = τ := congrArg Subtype.val u
  rw [← map_pow]
  exact congrArg ((mk _).comp j) (Subtype.ext (congrArg x (aux_eq_lem_13401 c.2 s (by rw [← map_pow, u]) (by rw [pow_right_comm, u]) (b τ)).symm))

end aux_sym_6671.aux_sym_2206.R
