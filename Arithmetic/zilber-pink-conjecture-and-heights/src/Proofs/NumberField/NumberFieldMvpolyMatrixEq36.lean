import Proofs.NumberField.NumberFieldDerivationMvpoly69
import Proofs.NumberField.NumberFieldMvpolyMatrix126
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.aux_sym_6276
open Matrix MvPolynomial NumberField aux_sym_6671.AuxNs6498 Subring aux_sym_1752 Filter Topology IsLocalRing
open aux_sym_7961 (AuxNs199 aux_sym_6279 aux_sym_10149 aux_sym_3254)
open aux_sym_4729.C (aux_sym_9917 aux_sym_5771 aux_sym_10005 AuxNs2430 auxDef_3671)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {j : Fin W.n} {l N : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l} (A : W.AuxNs5052 H N)
include A
theorem ideal_comap_eq_of_ring_hom_lem_3 (aux_sym_1508 : auxDef_13631) (aux_sym_3403 : matrixRingHomDef_5) (imp : ringHomComplexDerivDef_2) (pt : AuxNs189) (conn : aux_sym_7961.auxDef_13077) {R : Type} [CommRing R] [IsDomain R] {φ : W.S j →+* R} {g}
    (e : φ.Etale) (i : AuxNs199 (W.P j) W.𝒬 φ g) (q : Ideal R) (k : q.IsPrime) {R₀ n : ℕ} {υ : Fin n → R} {ζ : 𝓞 K} (aux_sym_7014 : aux_sym_9917 R₀ ζ)
    (aux_sym_619 : ∀ b, ((W.P j).t b).1 ∈ Set.range (W.f (W.i j))) {ρ : Option (Fin (C.r 3)) → W.S j}
    (aux_sym_2634 : ∀ i, (ρ i).1 = i.elim (W.κ ζ) (W.f (W.i j))) (aux_sym_6603 : aux_sym_5771 R₀ υ) (h_step_14060 : ∀ i, aux_sym_10005 R₀ υ (φ (ρ i)))
    (h_step_36088 : ∀ b d a, (∀ k, d (φ ((W.P j).t k)) = if b = k then 1 else 0) → aux_sym_10149 (W.P j) φ g d a →
      (∀ i, aux_sym_10005 R₀ υ (d (υ i))) ∧ ∀ i, aux_sym_10005 R₀ υ (a i)) :
    ∃ (a : DerivationMatrixDetStruct C s K N) (φ' : _) (g' : _), (W.RingHomStruct a j φ' g' ∧ AuxNs2430 R₀ a) ∧ ∃ q' : Ideal a.R, q'.IsPrime ∧ q'.comap φ' = q.comap φ := by
  obtain ⟨e0, ok, un, -, e1⟩ := A.aux_sym_4369 j
  have aux_sym_3994 := ((aux_sym_3403 _ _ _ e0).2.2.2.1 R φ).1.2 e
  obtain ⟨⟨d, du⟩, d1⟩ := aux_sym_1508 _ _ _ aux_sym_3994
  obtain ⟨c1, c2, aux_sym_10146⟩ := conn s _ R _ φ ok (aux_lem_27144 un φ) g i.1
  choose a ha using fun b => (c1 (d b) (((aux_sym_1508 _ _ _ e0).2 _ fun i j => (ok.dt i j).1).2 R φ
    ((d b).toLinearMap.toAddMonoidHom.comp φ.toAddMonoidHom) fun x y => (congrArg (d b) (map_mul φ x y)).trans
      (((d b).leibniz _ _).trans (congrArg _ (mul_comm _ _))))).exists
  have p1 := (pt D C s K W l H N A j).2.1
  have e2 := RingHom.Etale.stableUnderComposition _ _ (e1 (W.κ.codRestrict _ A.aux_mem_lem_64) fun _ => rfl) e
  rw [comp_eval₂Hom] at e2
  refine ⟨{
    R := R, dom := inferInstance, o := φ.comp (W.κ.codRestrict _ A.aux_mem_lem_64), t := φ ∘ (W.P j).t, d := d, dt := du, A := a
    un := map_natCast φ N ▸ (IsUnit.of_mul_eq_one (a := (N : W.S j)) ⟨_, (A.aux_sym_9409.1 le_rfl).2.1⟩
      (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))).map φ
    aux_sym_4369 := e2
    aux_sym_7285 := fun b b' => congrFun (c2 _ _ _ _ (ha b) (ha b') ((d1 d du).1 b b'))
    aux_sym_1211 := aux_sym_10146 d a ha (by rw [show (of fun i k => d i (φ ((W.P j).t k))) = 1 from Matrix.ext du, det_one]; exact isUnit_one)
    i := W.i j, f := fun l => φ ⟨_, A.aux_mem_lem_1739 l⟩, eta := aux_sym_36 A aux_sym_3403 e rfl
    aux_sym_7508 := fun x y E => W.aux_sym_3628 y (x.comp φ) ∧ E = g.map x * W.E j y
    aux_sym_4076 := (A.aux_eq_lem_16425 j).imp fun T u => ⟨u.1, fun l m => (u.2 l (.inr m)).elim fun P q => (IsUnit.of_mul_eq_one
      (⟨_, aux_lem_80 A.aux_mem_lem_64 A.aux_mem_lem_1739 P⟩ * ⟨_, (A.aux_sym_9409.1 le_rfl).2.2⟩) (Subtype.ext ((mul_assoc _ _ _).symm.trans ((congrArg (· * (W.h (W.i j) j 1)⁻¹)
        (show W.f (W.i j) l * eval₂ W.κ (W.f (W.i j)) P = W.h (W.i j) j 1 by rw [aux_sym_1752.h, q, eval₂_mul, eval₂_X] <;> rfl)).trans
        (mul_inv_cancel₀ (A.gen j).2.1))))).map φ⟩
    all := fun x => ⟨fun ⟨y, _, u, _⟩ c => (p1 _).1.1 ⟨y, u⟩ ⟨_, A.aux_mem_lem_64 c⟩ c rfl, fun u =>
      ((p1 (x.comp φ)).1.2 fun b c k => (Subtype.ext k : b = ⟨_, A.aux_mem_lem_64 c⟩) ▸ u c).imp fun _ k => ⟨_, k, rfl⟩⟩
    fr := ?_
    aux_sym_5950 := ?_ }, φ, g, ⟨⟨⟨e, i⟩, fun b => ⟨rfl, ha b⟩, fun _ _ _ => Iff.rfl⟩, n, υ, ζ, aux_sym_6603, aux_sym_7014,
      (congrArg (fun r => aux_sym_10005 R₀ υ (φ r)) (Subtype.ext (aux_sym_2634 none))).mp (h_step_14060 none),
      fun l => (congrArg (fun r => aux_sym_10005 R₀ υ (φ r)) (Subtype.ext (aux_sym_2634 (some l)))).mp (h_step_14060 (some l)),
      fun b => ⟨(aux_sym_619 b).imp fun _ h => congrArg φ (Subtype.ext h), h_step_36088 b _ _ (du b) (ha b)⟩⟩, q, k, rfl⟩
  · rintro x y _ ⟨u, rfl⟩
    obtain ⟨-, f1, f2⟩ := A.fr j y _ u
    have t := A.aux_ne_zero_lem_1060 u.aux_sym_208 u.le
    refine ⟨u.aux_sym_208, (f1 _ (aux_lem_110 i x)).1, fun l => (eq_div_iff t).1 ((u ⟨_, A.aux_mem_lem_1739 l⟩).aux_lem_361 (A.aux_lem_22957 u.aux_sym_208 t l)), fun y' E' => ⟨?_, ?_⟩⟩
    · rintro ⟨u', rfl⟩
      obtain ⟨γ, m, rfl⟩ := ((p1 _).2 y y' u).1 u'
      exact ⟨γ, m, rfl, by rw [Matrix.mul_assoc, f2 γ m]⟩
    rintro ⟨γ, m, rfl, k⟩
    refine ⟨((p1 _).2 y _ u).2 ⟨γ, m, rfl⟩, ?_⟩
    have := congrArg (· * γ⁻¹.1.map (Int.cast : ℤ → ℂ)) k
    simpa only [← f2 γ m, Matrix.mul_assoc, show γ.1.map (Int.cast : ℤ → ℂ) * γ⁻¹.1.map Int.cast = 1 from (L.aux_eq_lem_10532 γ).1,
      Matrix.mul_one] using this
  rintro x _ _ w ⟨u, rfl⟩ r rfl
  obtain ⟨ξ, rfl, h⟩ := aux_sym_5950 A aux_sym_1508 imp e aux_sym_3994 du ha u r
  exact ⟨ξ, fun z => g.map (ξ z) * W.E j (w z), rfl, rfl, h.mono fun z h => ⟨⟨h.1, rfl⟩, h.2⟩⟩
omit A

theorem aux_lem_647 (aux_sym_5928 : auxDef_10081) (aux_sym_1508 : auxDef_13631) (aux_sym_3403 : matrixRingHomDef_5) (imp : ringHomComplexDerivDef_2) (aux_sym_9403 : powerSeriesRingHomComplexDef) (pt : AuxNs189) (reg : auxDef_9754) (aux_sym_868 : complexDef_492)
    (conn : aux_sym_7961.auxDef_13077) : auxDef_3671 := fun D C s K W l H N A R₀ ⟨_, ζ, aux_sym_7014, z⟩ G => by
  have k : ∀ j (𝔪 : MaximalSpectrum (W.S j)), ∃ (a : DerivationMatrixDetStruct C s K N) (φ : _) (g : _), (W.RingHomStruct a j φ g ∧ AuxNs2430 R₀ a) ∧
      ∃ q : Ideal a.R, q.IsPrime ∧ q.comap φ = 𝔪.asIdeal := fun j 𝔪 => by
    obtain ⟨aux_sym_619, ρ, aux_sym_2634, sl⟩ := z j
    obtain ⟨U, _, _, ι, g, n, υ, q, -, a, b, c, e, aux_sym_6603, h_step_14060, h_step_36088⟩ := sl 𝔪.asIdeal 𝔪.isMaximal
      (by rw [Nat.cast_one]; exact (Ideal.ne_top_iff_one _).1 𝔪.isMaximal.ne_top)
    exact e ▸ ideal_comap_eq_of_ring_hom_lem_3 A aux_sym_1508 aux_sym_3403 imp pt conn a b q c aux_sym_7014 aux_sym_619 aux_sym_2634 aux_sym_6603 h_step_14060 h_step_36088
  choose a φ g h1 h2 using k
  choose E hE using fun j => (aux_sym_5928 _ _ (fun 𝔪 => (a j 𝔪).R) (φ j) fun 𝔪 => (h1 j 𝔪).1.aux_sym_4369.1).2 ⊥ fun 𝔪 m _ => ⟨⟨𝔪, m⟩, h2 j _⟩
  obtain ⟨𝒢, pr, ok⟩ : ∃ 𝒢, (∀ g ∈ 𝒢, AuxNs2430 R₀ g) ∧ W.ringHomDef_64 N 𝒢 := ⟨⋃ j, a j '' E j, fun _ m =>
    (Set.mem_iUnion.1 m).elim fun j ⟨𝔪, _, e⟩ => e ▸ (h1 j 𝔪).2, Set.finite_iUnion fun j => (E j).finite_toSet.image _, fun _ m =>
    (Set.mem_iUnion.1 m).imp fun j ⟨𝔪, _, e⟩ => e ▸ ⟨_, _, (h1 j 𝔪).1⟩, fun j k _ _ x => by
      obtain ⟨𝔪, m, y, e⟩ := hE j k x fun _ z => (congrArg x z).trans x.map_zero
      exact ⟨_, Set.mem_iUnion.2 ⟨j, 𝔪, m, rfl⟩, _, _, y, (h1 j 𝔪).1, e⟩⟩
  clear hE E h1 h2 g φ a
  refine ⟨𝒢, ok, ⟨⟨ok.1, A.fin.1, A.fin.2.1⟩, fun y m => ?_, fun p p1 n v y ⟨i, m, t, r, T, hT, u⟩ => ?_,
    fun a ha a' ha' σ d α β x x' y y' E E' F F' u u' c f h m m' aux_sym_3262 aux_sym_9003 aux_sym_6212 aux_sym_2337 aux_sym_4882 e => ?_,
    fun p p1 n v d al a ha a' ha' α x x' y E E' c h aux_sym_9003 aux_sym_6212 r r' e => ?_⟩, pr⟩
  · obtain ⟨i, t⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
    obtain ⟨T, hT, u⟩ := (C.base 3 three_pos dvd_rfl).1.model.aux_sym_4076 y m
    obtain ⟨j, k⟩ := AuxNs334 ⊤ A (aux_eq_lem_13739 (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')) m t (fun _ => trivial) hT fun l h =>
      aux_eq_lem_13739 (div_ne_zero (Finset.prod_ne_zero_iff.1 u l h) t)
    have := aux_sym_9066 m (show W.S j ≤ W.L y from fun _ u => ((aux_iff_lem_1181 m).1 (k u)).elim fun _ h => h.2.aux_sym_208)
    obtain ⟨a, ha, φ, g, x, b, e⟩ := ok.2.2 j ℂ _
    exact ⟨a, ha, x, _, (b.on _ _ _).2 ⟨e ▸ this, rfl⟩⟩
  · obtain ⟨j, k⟩ := AuxNs334 v.V A (aux_lem_26944 _ p1 n v.lt) m t r hT u
    obtain ⟨ε, q⟩ := ring_hom_exists_lem v fun _ u => (aux_iff_lem_1181 m).1 (k u)
    have := aux_lem_17476 v.V
    obtain ⟨a, ha, φ, g, x, b, e⟩ := ok.2.2 j _ ((residue v.V).comp ε)
    obtain ⟨x, ⟨rfl, -⟩, -⟩ := (aux_sym_9403 _ _ φ b.aux_sym_4369.1).1 v.V ε x e
    exact ⟨a, ha, aux_sym_5049 v x, _, (b.on _ _ _).2 ⟨q, rfl⟩, fun r => (x r).2⟩
  all_goals
    obtain ⟨j, φ, g, b⟩ := ok.2.1 a ha
    obtain ⟨j', φ', g', b'⟩ := ok.2.1 a' ha'
    obtain ⟨aux_sym_3055, rfl⟩ := (b.on _ _ _).1 aux_sym_9003
    obtain ⟨aux_sym_2416, rfl⟩ := (b'.on _ _ _).1 aux_sym_6212
  · rw [((b.on _ _ _).1 aux_sym_2337).2, ((b'.on _ _ _).1 aux_sym_4882).2]
    exact (aux_sym_868 D C s K W l H N A j j' σ d α β y y' u u' f h m m' aux_sym_3262).2.2.2 _ _ c aux_sym_3055.le aux_sym_2416.le e
  obtain ⟨c₀, q, q'⟩ := (A.hk j j' d α h).2 y aux_sym_3055.aux_sym_208 aux_sym_3055.le aux_sym_2416.le
  rw [Matrix.mul_assoc, q', ← Matrix.mul_assoc, ← Matrix.mul_assoc] at e
  obtain ⟨g₁, g1⟩ := b.aux_sym_4369.2.1.1.exists_right_inv
  rw [← mul_one c, ← map_one x.mapMatrix, ← g1, map_mul, ← mul_assoc, RingHom.mapMatrix_apply, ← eq_of_complex_lem_533 A aux_sym_3055.aux_sym_208 aux_sym_3055.le e]
  simp only [Matrix.mul_apply]
  have le : W.S j ⊔ W.pS α (W.S j') ⊔ aux_sym_2745 W.F v.V.toSubring ≤ W.aux_sym_5849 y v.V.toSubring :=
    sup_le (sup_le (fun z u => (aux_iff_lem_1181 aux_sym_3055.aux_sym_208).2 ⟨_, r _, aux_sym_3055 ⟨z, u⟩⟩) (by
      rintro _ ⟨z, u, rfl⟩
      exact (aux_iff_lem_1181 aux_sym_3055.aux_sym_208).2 ⟨_, r' _, (A.pull d α h y aux_sym_3055.aux_sym_208 _ _).2 (aux_sym_2416 ⟨z, u⟩)⟩))
      (aux_le_lem_7038 fun c h => (aux_iff_lem_1181 aux_sym_3055.aux_sym_208).2 ⟨_, h, A.aux_lem_23390 aux_sym_3055.aux_sym_208 c⟩)
  exact fun i k => sum_mem fun a _ => mul_mem (sum_mem fun b _ => mul_mem (r' _) ((q b a).int (fun _ u => (aux_iff_lem_1181 aux_sym_3055.aux_sym_208).1 (le u))
    ((((reg D C s K W l H N A j j').2.2 d α h).2 _ (G p p1 n v d al)).1 b a).2.2)) (r _)
end aux_sym_6671.aux_sym_2206.aux_sym_6276
