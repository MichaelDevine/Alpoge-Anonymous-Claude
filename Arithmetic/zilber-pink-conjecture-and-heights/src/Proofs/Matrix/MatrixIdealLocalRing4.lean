import Proofs.Derivation.DerivationMvpolyMatrixLe9
import Proofs.MvPolynomial.MvpolyPolyMatrix172
import Proofs.MvPolynomial.MvpolyMatrixDetLt2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.N
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424 IsLocalRing
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L : ℕ} {a : aux_sym_9729 e L} {A : Type} [CommRing A] {U : aux_sym_1547 e}

def aux_sym_9807 (a : aux_sym_9729 e L) : Subring a.R where
  carrier := {c | ∀ i, a.d i c = 0}
  mul_mem' h k i := by simp [h i, k i]
  one_mem' i := by simp
  add_mem' h k i := by simp [h i, k i]
  zero_mem' i := map_zero _
  neg_mem' h i := by simp [h i]
theorem aux_decl_349 {z} (h : z ∈ U.aux_sym_4509) : (e.ι.comp z).comp U.j = e.ι := congrArg e.ι.comp h
theorem aux_decl_203 (w : auxDef_6781) : X.aux_sym_9184 X.AuxStruct224 := X.aux_decl_203 aux_sym_6671.aux_sym_6522.aux_decl_309 aux_sym_6671.aux_sym_6522.aux_sym_121 aux_sym_6671.aux_sym_6522.aux_sym_7426 aux_sym_6671.aux_sym_6522.aux_sym_304 w
variable (ha : a ∈ e.𝒜 L)
include ha
theorem aux_sym_1457 (h : IsHausdorff (aux_sym_6695 p A) A) (x : a.R →+* A) (δ : aux_sym_10287 A) (f) : δ (x f) = ∑ j, δ (x (a.t j)) * x (a.d j f) :=
  let ⟨_, l⟩ := aux_sym_10933.aux_exists_lem_184 e ha; (aux_sym_6671.aux_sym_6522.aux_sym_3139 (aux_sym_10933.aux_lem_7800 e ha l)).aux_decl_49 pm δ f
theorem aux_sym_65 (x : a.R →+* U.S) {c} (h : ∀ i, a.d i c = 0) (δ : aux_sym_10287 U.S) : δ (x c) = 0 :=
  (aux_sym_1457 ha U.pad.2.toIsHausdorff x δ c).trans (by simp [h])
theorem aux_lem_12328 {n ε z} (h : aux_sym_7783 U (n := n) ε z) (x : a.R →+* U.S) {i} {y y' : U.S →+* e.w.V} (u : y (ε i) = 1) (u' : y' (ε i) = 1)
    (j : y'.comp U.j = y.comp U.j) {s E} (o : a.aux_sym_7508 (y.comp x) s E) : ∃ s E, a.aux_sym_7508 (y'.comp x) s E :=
  a.ex _ _ s E o fun _ k => (h.at u' (aux_sym_65 ha x k)).trans (j ▸ (h.at u (aux_sym_65 ha x k)).symm)
theorem aux_sym_9570 (κ : X.AuxStruct224 e) (e1 : auxDef_12116) (inc : ∀ (A : Type) [CommRing A] [IsDomain A] (g : aux_sym_5046 _ A), (p : A) ∈ (⊥ : Ideal A).jacobson →
    Lie.AuxNs120 e.H.L g → ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ aux_sym_5566.G e.H ⊤ (⊤ : Subring F) → ringHomSubringDef e.H g) {φ k} (l : AuxNs6498.Lift a φ)
    (I : aux_sym_10610 a U φ k) (u) (aux_sym_538 : I.c.G = aux_sym_2935 p e.H e.μ U.S * u) : ringHomSubringDef e.H u := by
  obtain ⟨u', a', -, e'⟩ := I.ok.2.2
  obtain rfl := aux_eq_lem_12943 U.pad.1 (aux_sym_538.symm.trans e')
  obtain ⟨aux_sym_7635, -, -, _, ⟨Y, t, rfl⟩, cm⟩ := I.fr
  obtain ⟨aux_sym_7712, aux_sym_2778⟩ := κ.aux_lem_20795 ha (κ.aux_decl_266 U.pad) t.1 (X.aux_lem_3969 t)
  refine ⟨a'.1, fun F _ f => ?_⟩
  obtain ⟨𝔪, m1, aux_sym_1112⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top f)
  obtain ⟨z, s, rfl⟩ := (e1 p _ _ U (aux_sym_8840 κ.aux_sym_7314 _)).2.2.1 𝔪 m1
  have aux_sym_7980 : ∀ {A : Type} [CommRing A], AuxNs4262 p A → (p : A) ∈ (⊥ : Ideal A).jacobson := fun h => (h.2.le_jacobson_bot _) pm
  have iY := inc _ _ (aux_sym_7980 κ.aux_sym_5994) (of_ring_hom_lem_48 aux_sym_7712 z).1 _ (residue _) (by
    rw [show (Y.map z).map (residue _) = (1 : aux_sym_5046 _ _).map ((residue _).comp z) from Matrix.ext fun i j =>
      Ideal.Quotient.eq.2 (map_sub z _ _ ▸ κ.ideal_eq_lem_64.ge (aux_sym_5684 z pm (aux_sym_2778 i j))), Matrix.map_one _ (map_zero _) (map_one _)]
    exact one_mem _)
  let τ := e.w.V.subtype.comp e.ι
  have aux_sym_6253 := inc _ _ (aux_sym_7980 κ.aux_sym_5994) (of_ring_hom_lem_48 a' z).1 ℂ τ (by
    obtain ⟨g, hg, eg⟩ := e.fld_1150.inr L a ha φ ((e.ι.comp z).comp I.x) l
    obtain ⟨-, -, g', hg', h_step_1272⟩ := κ.rel ℂ ⊤ τ (fun _ => trivial) _ (aux_sym_7635.2 ℂ (τ.comp z))
    have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 K.aux_decl_168.ne_zero
    have v := congrArg (·.map (τ.comp z)) cm
    simp only [aux_sym_538, Matrix.map_mul, eq_of_ring_hom_lem_222] at v
    have t : e.H.aux_sym_9569 e.μ (Units.mk0 _ p0) * aux_sym_2935 p e.H e.μ ℂ = (p : ℂ) • 1 := by
      rw [aux_sym_7836.AuxNs4060.aux_sym_9569, aux_sym_2935, diagonal_mul_diagonal, smul_one_eq_diagonal]
      refine congrArg _ (funext fun i => ?_)
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 (aux_sym_8164 e.toAuxStruct242 i)).2),
        ← zpow_add₀ p0, add_sub_cancel, zpow_one]
    have hT : e.H.aux_sym_9569 e.μ (Units.mk0 _ p0) ∈ aux_sym_5566.G e.H ⊤ (⊤ : Subring ℂ) :=
      Submonoid.mem_sup_left (S := aux_sym_5566.T e.H ⊤) (Submonoid.subset_closure ⟨_, _, trivial, trivial, rfl⟩)
    convert mul_mem hT
      (mul_mem (mul_mem (aux_sym_7635.2 ℂ ((τ.comp z).comp I.c.φ)) (mul_mem (iY.2 ℂ τ) hg)) hg') using 1
    refine smul_right_injective _ p0 ?_
    simp only []
    rw [← mul_smul_comm, ← smul_mul_assoc, ← mul_smul_comm, ← mul_smul_comm, ← eg]
    refine Eq.trans ?_ (congrArg (fun s => _ * (s * g')) v)
    rw [mul_assoc, h_step_1272, mul_one, ← mul_assoc, t, smul_one_mul]
    rfl)
  have := RingHom.ker_isPrime f
  exact (inc (U.S ⧸ RingHom.ker f) _ (Ideal.mem_jacobson_bot.2 fun r => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    simpa using (Ideal.mem_jacobson_bot.1 (aux_sym_7980 U.pad) r).map (mk (RingHom.ker f))) (of_ring_hom_lem_48 a' (mk (RingHom.ker f))).1 _
    (Ideal.Quotient.lift _ ((residue _).comp z) fun _ v => (residue_eq_zero_iff _).2 (κ.ideal_eq_lem_64.ge (aux_sym_1112 v))) (aux_sym_6253.2 _ (residue _))).2 F f.kerLift
omit ha

theorem aux_sym_5 (aux_sym_7314 : auxDef_6781) (el : aux_sym_8539) (aux_sym_10091 : aux_sym_8415) (eps : ringHomSumDef) (e1 : auxDef_12116) (e2 : auxDef_13114) (aux_sym_7858 : mvpolyDetRingHomDef) (inc : ringHomDef_184) (aux_sym_5134 : ringHomDef_172) (aux_sym_6274 : ringHomDef_82) : aux_sym_4453 :=
  ((aux_decl_203 aux_sym_7314).aux_decl_400 ((X.aux_sym_4258 inc).aux_decl_400 ((X.aux_sym_4258 aux_sym_5134).aux_decl_400 (X.aux_sym_4258 aux_sym_6274)))).mono fun {D _ p _} e ⟨κ, ⟨_, inc⟩, ⟨_, aux_sym_5134⟩, _, aux_sym_6274⟩ M aux_sym_3979 a ha => by
  classical
  have w := aux_sym_8840 aux_sym_7314 e.toLoc
  obtain ⟨-, -, aux_sym_1632, -, aux_sym_8152, -, aux_sym_6786, -⟩ := aux_sym_7314.2 p e.toLoc
  obtain ⟨B, y, aux_sym_6810, b⟩ := aux_sym_151 (W := e.W) aux_sym_10091 w.1 ⟨a.aux_sym_6746, a.aux_sym_7045⟩ a.aux_sym_4369
  obtain ⟨n, ε, z, h⟩ := aux_sym_2745 w e1 e2 aux_sym_7858 B
  have aux_sym_5336 : ∀ (A : Type) [CommRing A] (j : e.W →+* A) (ξ : a.R →+* A), IsAdicComplete (aux_sym_6695 p A) A → aux_sym_10149 A → ∀ c ∈ aux_sym_9807 a, ξ c ∈ j.range :=
    fun A _ j ξ c q f k => by
      obtain ⟨v, ⟨rfl, rfl⟩, -⟩ := b A j ξ c
      exact (aux_sym_357 h.1 q v).elim fun i t => ⟨_, (h.at t (aux_sym_65 ha y k)).symm⟩
  refine ⟨fun c k => ⟨fun x => aux_sym_5336 _ _ x aux_sym_1632.2 aux_lem_31796 c k, fun A _ j x P q => aux_sym_5336 A j x P.2 (aux_lem_7730 P.2.toIsHausdorff q) c k⟩, ?_,
    fun U x nb => ⟨fun A _ v c q => ?_, fun T hT z s o ho E f on u => ?_, fun φ k l hu => ?_⟩⟩
  · let G := Finset.univ.filter fun i => ∃ s E, a.aux_sym_7508 ((e.ι.comp (z i)).comp y) s E
    obtain ⟨U, π, h1, h2, -, -, h5⟩ := (e1 p _ _ B w).2.2.2.2.1 (∑ i ∈ G, ε i)
    refine ⟨U, π.comp y, ⟨fun i => (congrArg π (aux_sym_6810 i)).trans (h1.2 i), fun v j => ?_⟩, fun A _ j ξ c ⟨h_step_30717, s, E, o, k⟩ => ?_⟩
    · obtain ⟨i, m, t⟩ := Finset.exists_ne_zero_of_sum_ne_zero (map_sum (v.comp π) ε G ▸ (h2.map v).ne_zero :)
      obtain ⟨s, E, o⟩ := (Finset.mem_filter.1 m).2
      exact aux_lem_12328 ha h y ((congrArg e.ι (h.2 i).2.1).trans (map_one _)) ((aux_lem_31796.2 _ ((h.1.idem i).map _)).resolve_left t)
        (((h1.aux_sym_4775 v).trans j).trans (aux_decl_349 (h.2 i).1).symm) o
    · obtain ⟨v, ⟨rfl, rfl⟩, aux_sym_6921⟩ := b A j ξ c
      obtain ⟨v₀, ⟨rfl, j₀⟩, -⟩ := b _ e.ι h_step_30717 aux_sym_1632.2
      obtain ⟨i₀, t⟩ := aux_sym_357 h.1 aux_lem_31796 v₀
      have t : ∀ c ∈ aux_sym_9807 a, v₀ (y c) = e.ι (z i₀ (y c)) := fun c k => j₀ ▸ h.at t (aux_sym_65 ha y k)
      obtain ⟨r, q, u⟩ := h5 A v c (by
        rw [map_sum, Finset.sum_subset G.subset_univ fun i m g => ?_, ← map_sum, h.1.complete, map_one]
        · exact isUnit_one
        obtain ⟨c, m, g⟩ : ∃ c ∈ aux_sym_9807 a, ¬ (p : e.W) ∣ (z i).comp y c - (z i₀).comp y c := by
          by_contra! q
          exact g (Finset.mem_filter.2 ⟨m, a.ex _ _ s E o fun c k => (congrArg e.ι (b.aux_sym_6944 w
            ((Ideal.Quotient.isDomain_iff_prime _).1 (e.fld_1150.phi _ a ha).1) κ.aux_sym_3329 aux_sym_8152.1 h (aux_sym_9807 a) (fun _ => aux_sym_65 ha y)
            (fun c k i => a.aux_sym_6746.1 (by simpa using k i)) q c k)).trans (t c k).symm⟩)
        obtain ⟨r, q, q'⟩ := k c m
        obtain rfl := aux_injective_lem_273 _ (q.trans (t c m))
        refine ((aux_lem_4324 w.2.1 w.2.2.1 g).map (v.comp B.j)).mul_left_eq_zero.1 ?_
        rw [map_sub, mul_sub, sub_eq_zero]
        exact ((map_mul v _ _).symm.trans (congrArg v ((h.2 i).2.2 _ (aux_sym_65 ha y m))).symm).trans
          ((map_mul v _ _).trans (congrArg _ q')))
      subst q
      exact ⟨r, ⟨rfl, (h1.aux_sym_4775 r).symm⟩, fun r' ⟨q, q'⟩ => u _ (aux_sym_6921 _ ⟨q, (h1.aux_sym_4775 _).trans q'⟩)⟩
  · obtain ⟨n, ε, z, h⟩ := aux_sym_2745 w e1 e2 aux_sym_7858 U
    obtain ⟨i, t⟩ := aux_sym_357 h.1 (aux_lem_7730 c q) v
    obtain ⟨s, E, o⟩ := nb.2 _ (aux_decl_349 (h.2 i).1)
    exact ⟨_, s, E, o, fun c k => ⟨_, rfl, h.at t (aux_sym_65 ha x k)⟩⟩
  · obtain ⟨π, ⟨rfl, j⟩, -⟩ := b U.S U.j x U.pad.2
    have h0 : aux_sym_10576 B U π := ⟨j, fun i => (congrArg π (aux_sym_6810 i)).symm.trans (nb.1 i)⟩
    obtain ⟨V, ρ, h1, h2, -, -, h5⟩ := (e1 p _ _ U w).2.2.2.2.1 f
    obtain ⟨v, q, -⟩ := h5 _ (e.ι.comp z) aux_sym_1632.2 (u.map e.ι)
    obtain ⟨r, aux_sym_783, k⟩ := up aux_sym_1632.2 el eps w e1 aux_sym_7858 (fun c m => (X.aux_lem_28916 _ aux_sym_1632.1.ne_zero m).imp fun _ t =>
      t (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self c) _)) (fun c => (aux_sym_6786 c).imp fun _ => (X.aux_sym_4537 _ _).2) (h0.comp h1) v
    obtain ⟨n, c, g, t⟩ := b.gen r
    have t : ∀ ζ : B.S →+* e.w.V, ζ.comp B.j = e.ι → (p : e.w.V) ∣ ζ r - ∑ l, e.ι (c l) * ζ.comp y (g l) := fun ζ j => by
      simpa [← j] using of_ring_hom_lem_150 ζ (mem_span_singleton.1 t)
    obtain ⟨α, ξ, E', al, aux_sym_10396, u'⟩ := e.fld_1150.fld_1698 M aux_sym_3979 a ha T hT _ o ho E n (fun l => e.ι (c l)) g on
      (aux_lem_11361 aux_sym_1632.2 ((congrArg IsUnit (DFunLike.congr_fun q (π r))).mp aux_sym_783) (dvd_sub_comm.1 (t ((e.ι.comp z).comp π) ((h0.aux_sym_4775 _).trans (aux_decl_349 s)))))
    obtain ⟨ζ, ⟨rfl, j'⟩, -⟩ := b _ e.ι ξ aux_sym_1632.2
    obtain ⟨z', rfl⟩ := k ζ j' (aux_lem_11361 aux_sym_1632.2 u' (t ζ j'))
    exact ⟨α, E', z'.comp ρ, al, (h0.aux_sym_4775 _).symm.trans j', aux_sym_10396, h2.map z'⟩
  · have ok := aux_sym_10933.aux_lem_7800 e ha l
    obtain ⟨I, rfl⟩ := (aux_sym_5134 _ _ _ ok _ rfl _ U w κ.aux_sym_3329).1 x nb.1 hu
    exact aux_sym_6274 _ _ _ ok _ rfl _ U w κ.aux_sym_3329 I k (aux_sym_9570 ha κ e1 inc l I)

end aux_sym_6671.aux_sym_6390.N
