import Proofs.Derivation.DerivationMatrixSubmodule5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_6424
open Matrix TrivSqZeroExt
open aux_sym_7836 (AuxNs4060)
variable {n l p m : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A R : Type} [CommRing A] [CommRing R]
  {a : AuxStruct76 n m R} {x x' : R →+* A} {G G' : aux_sym_5046 n A} {φ : A →+* A}

variable (m A) in
abbrev AuxNs4330 := TrivSqZeroExt A (Fin m → A)
variable (a x) in
def ringHomDef_96 : R →+* AuxNs4330 m A where
  toFun f := (x f, fun j => x (a.d j f))
  map_one' := TrivSqZeroExt.ext (map_one x) (funext fun j => (congrArg x (a.d j).map_one_eq_zero).trans (map_zero x))
  map_zero' := TrivSqZeroExt.ext (map_zero x) (funext fun j => (congrArg x (map_zero (a.d j))).trans (map_zero x))
  map_add' f g := TrivSqZeroExt.ext (map_add x f g) (funext fun j => (congrArg x (map_add (a.d j) f g)).trans (map_add x _ _))
  map_mul' f g := TrivSqZeroExt.ext (map_mul x f g) (funext fun j => show x (a.d j (f * g)) =
    x f * x (a.d j g) + x (a.d j f) * x g by simp [mul_comm])
def aux_sym_1431 (ε : Fin m → A) (s : ∀ v w, (ε ⬝ᵥ v) * (ε ⬝ᵥ w) = 0) : AuxNs4330 m A →+* A where
  toFun u := u.fst + ε ⬝ᵥ u.snd
  map_one' := by simp
  map_zero' := by simp
  map_add' u v := by simp only [fst_add, snd_add, dotProduct_add]; ring
  map_mul' u v := by
    rw [fst_mul, snd_mul, dotProduct_add, op_smul_eq_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination -s u.snd v.snd
theorem aux_sym_7478 : ∃ d : aux_sym_10287 (AuxNs4330 m A), ∀ u, d u = inr u.snd :=
  ⟨Derivation.mk' (AddMonoidHom.toIntLinearMap (AddMonoidHom.mk' (fun u : AuxNs4330 m A => (inr u.snd : AuxNs4330 m A)) fun u v => inr_add _ _ _))
    fun u v => show (inr (u * v).snd : AuxNs4330 m A) = u * inr v.snd + v * inr u.snd from
      TrivSqZeroExt.ext (by simp) (by simp [snd_mul]), fun _ => rfl⟩
def ringHomDef_140 : AuxNs4330 m A →+* A := (fstHom A A (Fin m → A)).toRingHom
theorem aux_lem_27460 (P : AuxNs4262 p A) : AuxNs4262 p (AuxNs4330 m A) := aux_lem_9676 (ι := Option (Fin m))
  { (Equiv.piOptionEquivProd (β := fun _ => A)).symm with map_add' := fun u v => funext fun i => by cases i <;> rfl } P
theorem alg_hom_lem_111 (L' : Lift p φ) : Lift p ((algebraMap A (AuxNs4330 m A)).comp (φ.comp ringHomDef_140)) := fun u => by
  obtain ⟨c, h⟩ := Ideal.mem_span_singleton.1 (L' u.fst)
  refine Ideal.mem_span_singleton.2 ⟨inl c - inr (u.fst ^ p.pred • u.snd), TrivSqZeroExt.ext ?_ ?_⟩
  · rw [fst_sub, fst_pow, fst_mul, fst_natCast, fst_sub, fst_inl, fst_inr, sub_zero]; exact h
  · rw [snd_sub, snd_pow, ← nsmul_eq_mul, snd_smul, snd_sub, snd_inl, snd_inr, zero_sub, smul_neg]; exact zero_sub _
theorem sum_eq_lem_487 (fb : derivationIdealRingHomDef_6 p H μ Λ a) (P : AuxNs4262 p A) (L' : Lift p φ) {ε : Fin m → A} (s : ∀ v w, (ε ⬝ᵥ v) * (ε ⬝ᵥ w) = 0)
    (aux_sym_9697 : (aux_sym_1431 ε s).comp (ringHomDef_96 a x) = x') (t : ∀ j, x' (a.t j) - x (a.t j) = ε j) (z : ∀ i, φ (ε i) = 0) (b : aux_sym_7528 p H a φ x G)
    (b' : aux_sym_7528 p H a φ x' G') : G' = G - G * ad H.L A (∑ j, ε j • fun c => x (a.A j c)) := by
  obtain ⟨⟨M, c, -⟩, k⟩ := fb _ _ (ringHomDef_96 a x) (aux_lem_27460 P) (alg_hom_lem_111 L')
  obtain ⟨d, hd⟩ := aux_sym_7478 (m := m) (A := A)
  obtain rfl : M.map ringHomDef_140 = G := (fb A φ x P L').1.unique (aux_lem_18129 c ringHomDef_140 rfl) b
  obtain rfl : M.map (aux_sym_1431 ε s) = G' := (fb A φ x' P L').1.unique (aux_sym_9697 ▸ aux_lem_18129 c (aux_sym_1431 ε s) (RingHom.ext fun u =>
    show φ (u.fst + ε ⬝ᵥ u.snd) = φ u.fst + ε ⬝ᵥ 0 by simp [dotProduct, z])) b'
  have aux_sym_9950 : ∀ u, aux_sym_1431 ε s (d u) = aux_sym_1431 ε s u - ringHomDef_140 u := fun u => (congrArg _ (hd u)).trans
    (show 0 + ε ⬝ᵥ u.snd = u.fst + ε ⬝ᵥ u.snd - u.fst by ring)
  have w : ∀ (j : Fin m) u, ε j * aux_sym_1431 ε s u = ε j * ringHomDef_140 u := fun j u => by
    have := s (Pi.single j 1) u.snd
    rw [dotProduct_single_one] at this
    exact (mul_add _ _ _).trans ((congrArg _ this).trans (add_zero _))
  have fl := ((k M c).2.1 d).trans ((congrArg (ad H.L _ · * M) (Finset.sum_eq_zero fun j _ =>
    (congrArg (· • _) ((hd _).trans (inr_zero _))).trans (zero_smul _ _))).trans (by rw [L.aux_eq_zero_lem_1359, zero_mul]))
  replace t : ∀ j, aux_sym_1431 ε s (d (ringHomDef_96 a x (a.t j))) = ε j := fun j =>
    (aux_sym_9950 _).trans ((congrArg (· - _) (DFunLike.congr_fun aux_sym_9697 _)).trans (t j))
  have aux_sym_10451 : ∀ f, x f = ringHomDef_140 (ringHomDef_96 a x f) := fun _ => rfl
  clear k c b b' aux_sym_9697 hd fb
  ext i j
  have := congrArg (aux_sym_1431 ε s) (congrFun₂ fl i j)
  rw [Matrix.add_apply, map_add, map_apply, aux_sym_9950, L.sum_eq_of_finset_lem_161, Finset.mul_sum, Matrix.sum_apply, map_sum] at this
  rw [L.sum_eq_of_finset_lem_161, Finset.mul_sum, Matrix.sub_apply, Matrix.sum_apply, eq_sub_iff_add_eq, ← sub_eq_zero, add_sub_right_comm]
  refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun q _ => ?_)) (this.trans (map_zero _))
  rw [L.aux_sym_8511, L.aux_sym_8511, mul_smul_comm, mul_smul_comm, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, t, w,
    show (fun c => x (a.A q c)) = ringHomDef_140 ∘ fun c => ringHomDef_96 a x (a.A q c) from rfl, aux_eq_lem_10227, ← Matrix.map_mul, map_apply]
theorem aux_sym_353 (o : a.AuxNs149 p H μ Λ) (fb : derivationIdealRingHomDef_6 p H μ Λ a) (P : AuxNs4262 p A) (L' : Lift p φ)
    (sq : ∀ f g, (x' f - x f) * (x' g - x g) = 0) (z : ∀ i, φ (x' (a.t i) - x (a.t i)) = 0) (b : aux_sym_7528 p H a φ x G)
    (b' : aux_sym_7528 p H a φ x' G') : G' = G - G * ad H.L A (∑ j, (x' (a.t j) - x (a.t j)) • fun c => x (a.A j c)) := by
  have := P.2
  have ch := aux_sym_6671.aux_sym_6522.aux_sym_9612.aux_decl_49 o.aux_sym_4369 (Ideal.mem_span_singleton_self (p : A)) (x := x) (δ := x'.toAddMonoidHom - x.toAddMonoidHom)
    (fun f g => show x' (f * g) - x (f * g) = x f * (x' g - x g) + x g * (x' f - x f) by
      rw [map_mul, map_mul]; linear_combination sq f g) o.dt
  exact sum_eq_lem_487 fb P L' (fun v w => (Finset.sum_mul_sum _ _ _ _).trans (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    rw [mul_mul_mul_comm, sq, zero_mul])) (RingHom.ext fun f => (congrArg (x f + ·) (ch f).symm).trans (add_sub_cancel _ _))
    (fun _ => rfl) z b b'

end aux_sym_6671.aux_sym_4504.aux_sym_6424
