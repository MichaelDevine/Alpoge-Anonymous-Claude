import Proofs.NumberField.NumberFieldMvpolyMatrix133
import Proofs.Derivation.DerivationMvpolyMatrixEq59

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.AuxNs6461
open Matrix MvPolynomial NumberField aux_sym_6671.AuxNs6498 Subring aux_sym_1752 AuxNs6506
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {p : ℕ} {v : aux_sym_360 p} {j j' : Fin W.n} {𝓗 : Set (aux_sym_5046 D.n ℚ)}
  {l N e : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l} (A : W.AuxNs5052 H N) {R R' U : Type} [CommRing R] [CommRing R'] [CommRing U]

def aux_sym_9174 (j : Fin W.n) : 𝓞 K →+* W.S j := W.κ.codRestrict _ A.aux_mem_lem_64
def aux_sym_5059 (j : Fin W.n) (l : Fin (C.r 3)) : W.S j := ⟨_, A.aux_mem_lem_1739 l⟩
theorem aux_eq_lem_13871 : aux_sym_5059 A j (W.i j) = 1 := Subtype.ext (div_self (A.aux_sym_1398 j))
theorem aux_decl_254 : ∃ b, b * eval₂ (aux_sym_9174 A j) (aux_sym_5059 A j) (W.U j) = 1 ∧ b.1 = (W.h (W.i j) j 1)⁻¹ := ⟨⟨_, (A.aux_sym_9409.1 le_rfl).2.2⟩, Subtype.ext
  ((congrArg (_ * ·) (eval₂_comp_left (W.S j).subtype (aux_sym_9174 A j) (aux_sym_5059 A j) _)).trans (inv_mul_cancel₀ (A.gen j).2.1)), rfl⟩
theorem mem_of_subring_lem_22 {T : Subring (W.S j)} (i : ∀ a b, a * b = 1 → b ∈ T → a ∈ T) (k : ∀ a, aux_sym_9174 A j a ∈ T) (f : ∀ l, aux_sym_5059 A j l ∈ T) (a) : a ∈ T := by
  obtain ⟨b, u, w⟩ := aux_decl_254 (j := j) A
  obtain ⟨_, m, e⟩ := (A.aux_sym_9409 (S := T.map (W.S j).subtype)).2 ⟨⟨fun a => ⟨_, k a, rfl⟩, fun l => ⟨_, f l, rfl⟩⟩,
    ⟨_, i ⟨_, (A.aux_sym_9409.1 le_rfl).2.1⟩ N (Subtype.ext (inv_mul_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne'))) (natCast_mem T N), rfl⟩,
    _, i _ _ u (eval₂_mem (fun _ _ => k _) f), w⟩ a.2
  exact Subtype.ext e ▸ m
theorem eq_of_ring_hom_lem_400 {μ ν : W.S j →+* R} (k : ∀ a, μ (aux_sym_9174 A j a) = ν (aux_sym_9174 A j a)) (f : ∀ l, μ (aux_sym_5059 A j l) = ν (aux_sym_5059 A j l)) : μ = ν :=
  RingHom.ext (mem_of_subring_lem_22 A (T := μ.eqLocus ν) (fun a b u (w : _ = _) => left_inv_eq_right_inv (a := μ b) (by rw [← map_mul, u, map_one])
    (by rw [w, ← map_mul, mul_comm, u, map_one])) k f)
theorem mem_of_subring_lem_6 {F : Type} [Field F] {S S' : Subring F} {T : Subring ↥(S ⊔ S')} (h : ∀ a, inclusion le_sup_left a ∈ T)
    (h' : ∀ a, inclusion le_sup_right a ∈ T) (a) : a ∈ T :=
  let ⟨_, m, e⟩ := sup_le (c := T.map (S ⊔ S').subtype) (fun b u => ⟨_, h ⟨b, u⟩, rfl⟩) (fun b u => ⟨_, h' ⟨b, u⟩, rfl⟩) a.2
  Subtype.ext e ▸ m
theorem of_subring_lem_17 {S : Subring W.F} {a : S} {O} (m : a.1 ∈ aux_sym_2745 W.F O) : IsAlgebraic ℤ a :=
  (isAlgebraic_algHom_iff S.subtype.toIntAlgHom S.subtype_injective).1 (aux_lem_2088 m)

variable {Q : Subring (𝓗 → W.F)} {μ : ↥(W.S j ⊔ aux_sym_2745 W.F (ringHomSubringComplexDef v)) →+* Q} {G : Fin (C.r 3) → Q}
variable (μ G j') in
structure DerivationRingHomComplexStruct {T : Type} [CommRing T] (lam : Q →+* T) (φ' : W.S j' →+* T) (d : Fin s.m → Derivation ℤ T T) (c : aux_sym_5046 s.N T) : Prop where
  mor : (W.P j).aux_sym_328 (lam.comp (μ.comp (inclusion le_sup_left))) (W.P j') φ' d c
  aux_sym_1508 : ∀ (R : Type) [CommRing R] (β : T →+* R) δ, aux_sym_1806 β δ → (∀ b, δ (lam (μ (inclusion le_sup_left ((W.P j).t b)))) = 0) → ∀ r, δ r = 0
  ev : ∀ y β (z : T →+* ℂ) a b w, (∀ q : Q, W.aux_sym_9184 y (q.1 β) (z (lam q))) → W.aux_sym_9184 y (W.c j j' β a b) w → z (c a b) = w
  ext : ∀ (R' : Type) [CommRing R'] (η : Q →+* R') (η' : W.S j' →+* R'), ∃ m : aux_sym_5046 s.N R', ∀ (R : Type) [CommRing R] (Λ : R' →+* R),
    (∀ l, Λ (η (G l)) = Λ (η (G (W.i j'))) * Λ (η' (aux_sym_5059 A j' l))) → (∀ a, Λ (η (μ (inclusion le_sup_left (aux_sym_9174 A j a)))) = Λ (η' (aux_sym_9174 A j' a))) →
      ∃ β : T →+* R, β.comp lam = Λ.comp η ∧ β.comp φ' = Λ.comp η' ∧ c.map β = m.map Λ
theorem aux_lem_20436 (t : Stab v C e 𝓗) (T : aux_sym_1097 Q μ G) (β : 𝓗) (l) : (G l).1 β = (G (W.i j')).1 β * W.π β (aux_sym_5059 A j' l) := by
  have := A.aux_ne_zero_lem_500 (t _ β.2).1 (A.aux_sym_1398 j')
  rw [T.g, T.g]; exact ((congrArg _ (A.aux_eq_lem_4550 (t _ β.2).1 _ l)).trans (by field_simp)).symm
theorem aux_sym_7115 (t : Stab v C e 𝓗) (T : aux_sym_1097 Q μ G) : ∃ (T : Type) (_ : CommRing T) (lam : Q →+* T), ∃ φ' d c, DerivationRingHomComplexStruct j' A μ G lam φ' d c := by
  obtain ⟨m, hc, hp⟩ := T.h j'
  have u : IsUnit fun β : 𝓗 => W.h (W.i j) j' β := Pi.isUnit_iff.2 fun β => (A.aux_ne_zero_lem_551 (t _ β.2).1 (A.aux_sym_1398 j)).isUnit
  have u' : IsUnit (inclusion (aux_le_lem_8121 m) ⟨_, m⟩) := let ⟨g, k⟩ := u.exists_right_inv; .of_mul_eq_one ⟨g, 1, by simp [k]⟩ (Subtype.ext k)
  have st : ∀ b, ∀ q ∈ aux_sym_1524 m, (fun β => W.d j b (q β)) ∈ aux_sym_1524 m := fun b q ⟨n, k⟩ => ⟨n + n, by
    convert sub_mem (mul_mem (pow_mem m n) (T.d b _ k)) (mul_mem (T.d b _ (pow_mem m n)) k) using 1
    ext β; simp only [Pi.mul_apply, Pi.sub_apply, Derivation.leibniz, smul_eq_mul, pow_add]; ring⟩
  let φ' : W.S j' →+* aux_sym_1524 m := (Pi.ringHom fun β : 𝓗 => (W.π β : W.F →+* W.F).comp (W.S j').subtype).codRestrict _ fun a => hp a a.2
  let d : Fin s.m → Derivation ℤ (aux_sym_1524 m) (aux_sym_1524 m) := fun b => .mk' (AddMonoidHom.mk' (fun q => ⟨_, st b q.1 q.2⟩) fun _ _ =>
    Subtype.ext (_root_.funext fun β => map_add (W.d j b) _ _)).toIntLinearMap fun _ _ => Subtype.ext (_root_.funext fun β => (W.d j b).leibniz _ _)
  let pr : 𝓗 → aux_sym_1524 m →+* W.F := fun β => (Pi.evalRingHom _ β).comp (aux_sym_1524 m).subtype
  have i : ∀ a b, (∀ β, pr β a = pr β b) → a = b := fun a b h => Subtype.ext (_root_.funext h)
  have aux_sym_9569 : ∀ r : aux_sym_1524 m, ∃ (n : ℕ) (q : Q), inclusion (aux_le_lem_8121 m) ⟨_, m⟩ ^ n * r = inclusion (aux_le_lem_8121 m) q := fun ⟨r, n, k⟩ => ⟨n, ⟨_, k⟩, rfl⟩
  refine ⟨aux_sym_1524 m, _, inclusion (aux_le_lem_8121 m), φ', d, of fun a b => ⟨_, (hc a b).1⟩, of_derivation_ring_hom_lem_3 pr i (fun _ _ _ => rfl) (.of_mul_eq_one
    (of fun a b => ⟨_, (hc a b).2⟩) (Matrix.ext fun a b => i _ _ fun β => (RingHom.map_matrix_mul _ _ a b (pr β)).trans (congrFun₂
      ((mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (A.hk j j' _ _ (t _ β.2).1).1.lie.1)).trans (map_one (pr β).mapMatrix).symm) a b)))
    fun β => ?_, fun R _ β δ k z r => ?_, fun y β z a b w h k => ?_, fun R' _ η η' => ?_⟩
  · rw [show (pr β).comp _ = (W.S j).subtype from RingHom.ext fun a => T.mu _ β]; exact (A.hk j j' _ _ (t _ β.2).1).1
  · have aux_sym_5336 := of_ring_hom_lem_180 k (inclusion (aux_le_lem_8121 m))
    have aux_sym_5555 := of_ring_hom_lem_180 aux_sym_5336 μ
    have aux_sym_7014 := aux_eq_zero_lem_574 T.aux_sym_4369.1 aux_sym_5336 (mem_of_subring_lem_6 (T := aux_sym_6806 aux_sym_5555) (aux_decl_49 (A.aux_sym_4369 j).1 (of_ring_hom_lem_180 aux_sym_5555 _) z) fun a =>
      eq_zero_of_ring_hom_lem_10 (F := aux_decl_12 W v) (of_ring_hom_lem_180 aux_sym_5555 (inclusion le_sup_right)) (of_subring_lem_17 (S := aux_sym_2745 _ _) a.2))
    obtain ⟨n, q, o⟩ := aux_sym_9569 r
    have := (k.2 _ r).symm.trans ((congrArg δ o).trans (aux_sym_7014 q))
    rw [show δ _ = 0 from (aux_sym_6806 k).pow_mem (aux_sym_7014 ⟨_, m⟩) n, zero_mul, add_zero] at this
    exact ((u'.pow n).map β).mul_right_eq_zero.1 this
  · obtain ⟨n, q, o⟩ := aux_sym_9569 ⟨_, (hc a b).1⟩
    refine ((u'.map z).pow n).mul_left_cancel (((congrArg (· * _) (map_pow z _ n)).symm.trans (map_mul z _ _).symm).trans ?_)
    exact (congrArg z o).trans ((h q).aux_lem_361 ((congrArg (W.aux_sym_9184 y · _) (congrArg (pr β) o)).mp (((h ⟨_, m⟩).pow n).mul k)))
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 (T.sp.ge trivial : (1 : Q) ∈ _)
  obtain ⟨k, sc⟩ := A.aux_sym_5205 j'
  obtain ⟨b, hb, -⟩ := aux_decl_254 (j := j') A
  choose n q o using fun a b => aux_sym_9569 ⟨_, (hc a b).1⟩
  refine ⟨of fun x y => ((∑ l, η (a l) * η' (aux_sym_5059 A j' l)) ^ k * η' b) ^ n x y * η (q x y), fun R _ Λ h h' => ?_⟩
  have g1 : Λ (η (G (W.i j'))) * Λ (∑ l, η (a l) * η' (aux_sym_5059 A j' l)) = 1 := by
    rw [← map_one Λ, ← map_one η, ← ha]
    simp only [map_sum, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [h l]; ring
  have g2 : Λ ((∑ l, η (a l) * η' (aux_sym_5059 A j' l)) ^ k * η' b) * Λ.comp η ⟨_, m⟩ = 1 := by
    rw [show (⟨_, m⟩ : Q) = eval₂ ((μ.comp (inclusion le_sup_left)).comp (aux_sym_9174 A j)) G (W.U j') from Subtype.ext (_root_.funext fun β =>
      ((eval₂_comp_left ((Pi.evalRingHom _ β).comp Q.subtype) _ _ _).trans (congrArg₂ (eval₂ · · _) (RingHom.ext fun a => T.mu _ β)
        (_root_.funext (T.g · β)))).symm), eval₂_comp_left, show (Λ.comp η).comp _ = (Λ.comp η').comp (aux_sym_9174 A j') from RingHom.ext h',
      show Λ.comp η ∘ G = _ from _root_.funext h, sc, show eval₂ _ (fun x => Λ (η' (aux_sym_5059 A j' x))) _ = _ from
        (eval₂_comp_left (Λ.comp η') _ (aux_sym_5059 A j') _).symm, map_mul, map_pow,
      mul_mul_mul_comm, ← mul_pow, mul_comm (Λ _), g1, one_pow, one_mul]
    exact (map_mul (Λ.comp η') _ _).symm.trans ((congrArg _ hb).trans (map_one _))
  obtain ⟨β, f⟩ := ring_hom_eq_lem_95 m u (Λ.comp η) (.of_mul_eq_one_right _ g2)
  have f' := RingHom.congr_fun f
  refine ⟨β, f, eq_of_ring_hom_lem_400 A (fun a => (congrArg β (i _ _ fun β => (A.aux_eq_lem_10789 a).trans (T.mu (inclusion le_sup_left (aux_sym_9174 A j a)) β).symm)).trans ((f' _).trans (h' a)))
    fun l => (IsUnit.of_mul_eq_one _ g1).mul_left_cancel ?_, Matrix.ext fun x y => ?_⟩
  · exact ((congrArg (· * _) (f' _)).symm.trans ((map_mul β _ _).symm.trans (congrArg β (i _ _ fun β => (aux_lem_20436 A t T β l).symm)))).trans
      ((f' _).trans (h l))
  have := (congrArg β (o x y)).trans (f' _)
  rw [map_mul, map_pow, show β _ = _ from f' _] at this
  rw [map_apply, map_apply, of_apply, of_apply, map_mul, map_pow, show Λ (η _) = _ from this.symm, ← mul_assoc, ← mul_pow, g2, one_pow, one_mul]

end aux_sym_6671.aux_sym_2206.AuxNs6461
