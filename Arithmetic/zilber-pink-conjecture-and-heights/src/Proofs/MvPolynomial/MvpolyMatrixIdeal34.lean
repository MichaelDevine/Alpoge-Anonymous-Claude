import Proofs.MvPolynomial.MvpolyPolyMatrix172
import Proofs.Matrix.MatrixDetSubmoduleEq54

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.AuxNs3383
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424 IsLocalRing
open Ideal (span mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)
open aux_sym_7836 (AuxNs4060)
open Lie (AuxNs120)
variable {p m : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {U V : aux_sym_8950 p W m}

section
variable (U) (𝒪 : Set (U.S →+* W))
def AuxNs6466 (f : U.S) : Prop := ∀ z ∈ U.aux_sym_4509, z ∈ 𝒪 → (p : W) ∣ z f
def aux_sym_995 (z : U.S →+* W) : Prop := ∀ f, AuxNs6466 U 𝒪 f → (p : W) ∣ z f
def aux_sym_5268 (z : U.S →+* W) : Prop := ∃ h, ¬ (p : W) ∣ z h ∧ ∀ f, AuxNs6466 U 𝒪 f → (p : U.S) ∣ h * f
variable {U 𝒪} {𝒪' : Set (U.S →+* W)} {z : U.S →+* W}
theorem aux_sym_297 (q : (aux_sym_6695 p A).IsPrime) {a b : A} (h : (p : A) ∣ a * b) (k : ¬ (p : A) ∣ a) : (p : A) ∣ b :=
  mem_span_singleton.1 ((q.mem_or_mem (mem_span_singleton.2 h)).resolve_left (mt mem_span_singleton.1 k))
theorem aux_sym_995.ex (c : aux_sym_995 U 𝒪 z) {h} (k : ¬ (p : W) ∣ z h) : ∃ y ∈ U.aux_sym_4509, y ∈ 𝒪 ∧ ¬ (p : W) ∣ y h :=
  by_contra fun n => k (c h fun y s o => by_contra fun u => n ⟨y, s, o, u⟩)
theorem aux_sym_995.aux_decl_243 (c : aux_sym_995 U 𝒪 z) : aux_sym_5268 U 𝒪' z → ∃ y ∈ U.aux_sym_4509, y ∈ 𝒪 ∧ aux_sym_5268 U 𝒪' y := fun ⟨h, a, b⟩ =>
  let ⟨y, s, o, u⟩ := c.ex a; ⟨y, s, o, h, u, b⟩
variable (w : aux_sym_4396 p W)
include w
theorem aux_sym_5268.aux_decl_224 : aux_sym_5268 U 𝒪 z → aux_sym_995 U 𝒪 z := fun ⟨_, a, b⟩ f v => aux_sym_297 w.2.2.1.isPrime (map_mul z _ f ▸ of_ring_hom_lem_150 z (b f v)) a
variable (aux_sym_4847 : auxDef_12116)
include aux_sym_4847
theorem co (z : U.S →+* W) : ∃ ε, ∃ P : Ideal U.S, ¬ (p : W) ∣ z ε ∧ P.IsPrime ∧ ∀ f, f ∈ P ↔ (p : U.S) ∣ ε * f := by
  obtain ⟨-, -, -, -, -, n, ε, o, q⟩ := aux_sym_4847 p W m U w
  obtain ⟨i, hi⟩ : ∃ i, z (ε i) ∉ aux_sym_6695 p W := not_forall.1 fun h => w.2.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (by
    rw [← map_one z, ← o.complete, map_sum]; exact sum_mem fun i _ => h i))
  exact ⟨ε i, _, mt mem_span_singleton.2 hi, q i, fun f => Ideal.mem_span_pair.trans ⟨fun ⟨a, b, e⟩ =>
    ⟨ε i * a, by linear_combination (-ε i) * e - b * (o.idem i).eq⟩, fun ⟨c, e⟩ => ⟨c, f, by linear_combination -e⟩⟩⟩
theorem aux_sym_995.aux_decl_142 (c : aux_sym_995 U 𝒪' z) (k : ∀ y ∈ U.aux_sym_4509, y ∈ 𝒪' → aux_sym_5268 U 𝒪 y) : aux_sym_5268 U 𝒪 z := by
  obtain ⟨ε, P, a, q, e⟩ := co w aux_sym_4847 z
  obtain ⟨y, s, o, u⟩ := c.ex a
  obtain ⟨h, b, d⟩ := k y s o
  exact ⟨ε, a, fun f v => (e f).1 ((q.mem_or_mem ((e _).2 ((d f v).mul_left ε))).resolve_left fun t =>
    b (aux_sym_297 w.2.2.1.isPrime (map_mul y ε h ▸ of_ring_hom_lem_150 y ((e h).1 t)) u))⟩
theorem fin {ι : Type} [Fintype ι] {𝒪 : ι → Set (U.S →+* W)} (d : U.aux_sym_10647 {y | ∃ i, y ∈ 𝒪 i}) (z : U.S →+* W) : ∃ i, aux_sym_5268 U (𝒪 i) z := by
  obtain ⟨ε, P, a, q, e⟩ := co w aux_sym_4847 z
  by_contra n
  choose f v u using fun i => show ∃ f, AuxNs6466 U (𝒪 i) f ∧ f ∉ P from by_contra fun t =>
    n ⟨i, ε, a, fun f v => (e f).1 (by_contra fun s => t ⟨f, v, s⟩)⟩
  obtain ⟨i, -, h⟩ := Ideal.IsPrime.prod_mem_iff.1 ((e (∏ i, f i)).2 ((d _ fun y s ⟨i, o⟩ =>
    (v i y s o).trans (map_dvd y (Finset.dvd_prod_of_mem f (Finset.mem_univ i)))).mul_left ε))
  exact u i h
variable (aux_sym_5086 : aux_sym_7947) {π : U.S →+* V.S} (a : aux_sym_10576 U V π) {y : V.S →+* W}
include aux_sym_5086 a
theorem pull : aux_sym_5268 U 𝒪 (y.comp π) → aux_sym_5268 V {z | z.comp π ∈ 𝒪} y := fun ⟨h, b, c⟩ => ⟨π h, b, fun f v =>
  ((aux_sym_5086 p W m U w).2 V π a).1 {z | z ∈ 𝒪 ∨ (p : W) ∣ z h} (fun g k => (aux_sym_4847 p W m U w).2.2.2.1 g fun z s _ => by_contra fun n =>
    n (k z s (.inr (aux_sym_297 w.2.2.1.isPrime (by
      rw [← map_mul, mul_comm]; exact of_ring_hom_lem_150 z (c g fun z s o => k z s (.inl o))) n)))) _ fun z s o => by
    rw [map_mul]
    exact o.elim (fun o => (v z s o).mul_left _) fun o => o.mul_right _⟩
theorem push (d : V.aux_sym_9049) {𝒬} (k : ∀ z ∈ V.aux_sym_4509, z ∈ 𝒬 → z.comp π ∈ 𝒪) : aux_sym_5268 V 𝒬 y → aux_sym_5268 U 𝒪 (y.comp π) := fun ⟨h, b, c⟩ => by
  obtain ⟨ε, P, u, q, e⟩ := co w aux_sym_4847 (y.comp π)
  have i := (e p).2 (dvd_mul_left _ _)
  obtain ⟨Q, -, -, rfl⟩ := ((aux_sym_5086 p W m U w).2 V π a).2.2.2 P _ q d i fun f t =>
    mem_span_singleton.2 (aux_sym_297 d (map_mul π ε f ▸ of_ring_hom_lem_150 π ((e f).1 t)) (mt (of_ring_hom_lem_150 y) u))
  exact ⟨ε, u, fun f v => (e f).1 (Q.mem_of_dvd (aux_sym_297 d (c (π f) fun z s o => v _ ((a.aux_sym_4775 z).trans s) (k z s o)) (mt (of_ring_hom_lem_150 y) b))
    (map_natCast π p ▸ i))⟩
end

section
variable (el : aux_sym_8539) (eps : ringHomSumDef) [IsLocalRing A] (P : AuxNs4262 p A)
include P
theorem pm : aux_sym_6695 p A ≤ maximalIdeal A := haveI := P.2
  (IsAdicComplete.le_jacobson_bot _).trans (jacobson_eq_maximalIdeal ⊥ bot_ne_top).le
include el eps
theorem aux_lem_361 (hp : p.Prime) {η : R →+* S} (c : AuxNs4262 p S) (t : AuxNs2954 p η) {x y : S →+* A} (e : x.comp η = y.comp η)
    (r : (residue A).comp x = (residue A).comp y) : x = y := by
  refine (el p R S A η hp c t _ P.2 (mem_span_singleton_self _) (y.comp η) ((mk _).comp y) rfl).unique ⟨RingHom.ext fun s => ?_, e⟩ ⟨rfl, rfl⟩
  obtain ⟨f, f1, f2⟩ := t
  obtain ⟨n, a, b, aux_sym_1303, h⟩ := eps _ _ f f1
  let q := fun x : S →+* A => Ideal.quotientMap (aux_sym_6695 p A) x (aux_sym_6671.aux_sym_6522.aux_le_lem x)
  let ρ : A ⧸ aux_sym_6695 p A →+* ResidueField A := Ideal.Quotient.factor (pm P)
  have r' : ρ.comp (q y) = ρ.comp (q x) := Ideal.Quotient.ringHom_ext r.symm
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (∑ l, q x (a l) * q y (b l))
  have : IsUnit u := (residue_ne_zero_iff_isUnit u).1 (by
    have : ρ (mk _ u) = ρ.comp (q x) (∑ l, a l * b l) := by
      rw [hu, map_sum, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, map_mul, ← DFunLike.congr_fun r' (b l)]; rfl
    rw [aux_sym_1303, map_one] at this
    exact ne_of_eq_of_ne this one_ne_zero)
  exact sub_eq_zero.1 ((hu ▸ this.map (mk _)).mul_right_eq_zero.1 (h _ (q x) (q y) (Ideal.Quotient.ringHom_ext (by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, f2]; exact congrArg (mk _).comp e)) (mk _ s)))
theorem eq_of_ring_hom_lem_148 (w : aux_sym_4396 p W) (aux_sym_4847 : auxDef_12116) {ι : W →+* A} (s : ∀ x, ∃ a, x - ι a ∈ maximalIdeal A) {y : U.S →+* A} (j : y.comp U.j = ι)
    {τ : Fin m → W} (t : ∀ i, y (U.t i) = ι (τ i)) : ∃ z ∈ U.aux_sym_4509, y = ι.comp z := by
  have j' : ∀ a, y (U.j a) = ι a := DFunLike.congr_fun j
  obtain ⟨x, x1, aux_sym_9368⟩ := (aux_sym_4847 p W m U w).2.2.1 _ (RingHom.ker_isMaximal_of_surjective ((residue A).comp y) fun c => by
    obtain ⟨c, rfl⟩ := residue_surjective c
    obtain ⟨a, h⟩ := s c
    exact ⟨U.j a, (congrArg (residue A) (j' a)).trans (Ideal.Quotient.eq.2 h).symm⟩)
  have aux_sym_9616 : ∀ a, x (U.j a) = a := DFunLike.congr_fun x1
  have k : ∀ f a, residue A (y f) = residue A (ι a) ↔ mk (aux_sym_6695 p W) (x f) = mk _ a := fun f a => by
    rw [Ideal.Quotient.eq, ← sub_eq_zero, ← map_sub, ← j', ← map_sub]
    simpa only [Ideal.mem_comap, map_sub x, aux_sym_9616, RingHom.mem_ker, RingHom.comp_apply] using SetLike.ext_iff.1 aux_sym_9368 (f - U.j a)
  obtain ⟨z, ⟨aux_sym_7014, aux_sym_619⟩, -⟩ := el p _ _ W _ w.1 U.pad U.aux_sym_4369 _ w.2.1.2 (mem_span_singleton_self _) (MvPolynomial.eval τ) ((mk _).comp x)
    (MvPolynomial.ringHom_ext (fun a => by simp [aux_sym_9616]) fun i => by simpa using (k _ _).1 (congrArg _ (t i)))
  refine ⟨z, RingHom.ext fun a => by simpa using DFunLike.congr_fun aux_sym_619 (.C a), aux_lem_361 el eps P w.1 U.pad U.aux_sym_4369 ?_
    (RingHom.ext fun f => (k f _).2 (DFunLike.congr_fun aux_sym_7014 f).symm)⟩
  rw [RingHom.comp_assoc, aux_sym_619]
  exact MvPolynomial.ringHom_ext (fun a => by simp [j']) fun i => by simp [t]
end

theorem int (hp : p.Prime) (r : IsRegular (p : A)) (q : (aux_sym_6695 p A).IsPrime) {φ : A →+* A} (l : Lift p φ) (s k : ℕ) :
    ∀ y, (p : A) ^ k ∣ y - p ^ s * φ y → ∃ a : ℤ, (p : A) ^ k ∣ y - a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rintro y ⟨c, h⟩
    obtain ⟨a, ⟨x, u⟩, v⟩ : ∃ a : ℤ, (p : A) ∣ y - a ∧ (a : A) = p ^ s * a := by
      rcases s with _ | s
      · have := Fact.mk hp
        have : CharP (aux_sym_6695 p A).ResidueField p := (CharP.charP_iff_prime_eq_zero hp).2 (by
          rw [← map_natCast (algebraMap A _), Ideal.algebraMap_residueField_eq_zero]; exact mem_span_singleton_self _)
        obtain ⟨a, e⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p (x := algebraMap A (aux_sym_6695 p A).ResidueField y)).2 (by
          obtain ⟨d, t⟩ := mem_span_singleton.1 (l y)
          rw [← sub_eq_zero, ← map_pow, ← map_sub, Ideal.algebraMap_residueField_eq_zero]
          exact mem_span_singleton.2 ⟨-d - p ^ k * c, by linear_combination -t - h⟩))
        exact ⟨a, mem_span_singleton.1 (Ideal.algebraMap_residueField_eq_zero.1 (by rw [map_sub, map_intCast, e, sub_self])), by simp⟩
      exact ⟨0, ⟨p ^ s * φ y + p ^ k * c, by push_cast; linear_combination h⟩, by simp⟩
    have u' := congrArg φ u
    rw [map_sub, map_intCast, map_mul, map_natCast] at u'
    obtain ⟨b, d, e⟩ := ih x ⟨c, r.1 (show (p : A) * _ = p * _ by linear_combination h - u + p ^ s * u' - v)⟩
    exact ⟨a + p * b, d, by push_cast; linear_combination u + p * e⟩

variable {n l k : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {g g' g'' f f' G G' ε : aux_sym_5046 n A} {φ : A →+* A}
theorem aux_iff_lem_1207 : aux_sym_7783 p k g g' ↔ (mk (span {(p : A) ^ k})).mapMatrix g = (mk (span {(p : A) ^ k})).mapMatrix g' :=
  ⟨fun h => Matrix.ext fun i j => Ideal.Quotient.eq.2 (h i j), fun h i j => Ideal.Quotient.eq.1 (congrFun₂ h i j)⟩
theorem aux_lem_21491 (h : g = g') : aux_sym_7783 p k g g' := aux_iff_lem_1207.2 (congrArg _ h)
theorem aux_lem_28225 (h : aux_sym_7783 p k g g') : aux_sym_7783 p k g' g := aux_iff_lem_1207.2 (aux_iff_lem_1207.1 h).symm
theorem aux_lem_28918 (h : aux_sym_7783 p k g g') (h' : aux_sym_7783 p k g' g'') : aux_sym_7783 p k g g'' := aux_iff_lem_1207.2 ((aux_iff_lem_1207.1 h).trans (aux_iff_lem_1207.1 h'))
theorem aux_lem_30639 (f) (h : aux_sym_7783 p k g g') : aux_sym_7783 p k (f * g) (f * g') := aux_iff_lem_1207.2 (by rw [map_mul, map_mul, aux_iff_lem_1207.1 h])
theorem aux_sym_7422 (f) (h : aux_sym_7783 p k g g') : aux_sym_7783 p k (g * f) (g' * f) := aux_iff_lem_1207.2 (by rw [map_mul, map_mul, aux_iff_lem_1207.1 h])
theorem aux_lem_25242 (z : A →+* B) (h : aux_sym_7783 p k g g') : aux_sym_7783 p k (g.map z) (g'.map z) := fun i j =>
  mem_span_singleton.2 ((aux_lem_25522 z (mem_span_singleton.1 (h i j))).trans (map_sub z (g i j) (g' i j)).dvd)
theorem aux_sym_2275 (a : auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) g) {i j} (z : g i j ≠ 0) : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ :=
  sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (a.2 i j z).2)
theorem aux_lem_9930 (a : auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) g) : AuxNs6441 H μ g := fun _ _ h => by_contra fun z => h.ne (aux_sym_2275 a z)
theorem aux_eq_lem_13722 (a : auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) g) : aux_sym_2935 p H μ A * g = g * aux_sym_2935 p H μ A := Matrix.ext fun i j => by
  rw [aux_sym_2935, mul_diagonal, diagonal_mul]
  by_cases z : g i j = 0
  · simp [z]
  rw [aux_sym_2275 a z, mul_comm]
theorem aux_lem_11199 : AuxNs4126 p H μ k G → AuxNs6441 H μ G := fun ⟨_, a, _, e⟩ => e ▸ aux_sym_3805 (aux_lem_29681 _) (aux_lem_9930 a)
theorem aux_lem_21191 : AuxNs4126 p H μ k (aux_sym_2935 p H μ A) := ⟨1, aux_lem_28096, aux_lem_21491 rfl, (mul_one _).symm⟩
theorem of_ring_hom_lem_100 (z : A →+* B) : AuxNs4126 p H μ k G → AuxNs4126 p H μ k (G.map z) := fun ⟨_, a, c, e⟩ =>
  ⟨_, of_ring_hom_lem_48 a z, aux_lem_28918 (aux_lem_25242 z c) (aux_lem_21491 (map_one z.mapMatrix)), by rw [e, Matrix.map_mul, eq_of_ring_hom_lem_222]⟩
theorem aux_lem_14164 (a : auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) g) : AuxNs4126 p H μ k G → AuxNs4126 p H μ k (g * G * g⁻¹) := fun ⟨_, b, c, e⟩ =>
  ⟨_, aux_lem_31527 (aux_lem_31527 a b) (aux_lem_28887 a), aux_lem_28918 (aux_sym_7422 _ (aux_lem_30639 _ c)) (aux_lem_21491 (by rw [mul_one, mul_nonsing_inv _ (det_lem_27 a)])), by
    simp only [e, ← mul_assoc, aux_eq_lem_13722 a]⟩
theorem aux_eq_lem_3176 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (a : AuxNs6441 H μ f) : f * aux_sym_2935 p H μ A = aux_sym_2935 p H μ A * aux_sym_76 p H μ f := Matrix.ext fun i j => by
  rw [aux_sym_2935, mul_diagonal, diagonal_mul, aux_sym_76, of_apply]
  by_cases c : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ
  · simp [a i j c]
  have := abs_le.1 (w i); have := abs_le.1 (w j)
  rw [mul_comm, ← mul_assoc, ← pow_add]
  congr 2; omega
def aux_sym_7081 (A : Type) [CommRing A] (x : aux_sym_5046 n (ZMod (p ^ k))) : aux_sym_5046 n A := x.map fun c => ((c.cast : ℤ) : A)
theorem aux_lem_13290 (z : A →+* B) (x : aux_sym_5046 n (ZMod (p ^ k))) : (aux_sym_7081 A x).map z = aux_sym_7081 B x := Matrix.ext fun _ _ => map_intCast z _
variable (hp : p.Prime) (P : AuxNs4262 p A) (aux_sym_4565 : Lift p φ)
include hp P aux_sym_4565
theorem aux_sym_6944 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (q : (aux_sym_6695 p A).IsPrime) (s : AuxNs4126 p H μ k G) (s' : AuxNs4126 p H μ k G') (a : AuxNs6441 H μ f)
    (c : AuxNs4985 φ G G' f) : ∃ x : aux_sym_5046 n (ZMod (p ^ k)), aux_sym_7783 p k f (aux_sym_7081 A x) := by
  obtain ⟨u, -, u1, rfl⟩ := s
  obtain ⟨v, -, v1, rfl⟩ := s'
  rw [AuxNs4985, ← mul_assoc, aux_eq_lem_3176 w (aux_decl_667 a φ), mul_assoc, mul_assoc] at c
  have := aux_lem_28918 (aux_lem_28918 (aux_lem_28225 (aux_sym_7422 f v1)) (aux_lem_21491 (aux_eq_lem_12943 P.1 c))) (aux_lem_30639 _ u1)
  rw [one_mul, mul_one] at this
  choose x h using fun i j => int hp P.1 q aux_sym_4565 _ k _ (mem_span_singleton.1 (this i j))
  refine ⟨of fun i j => x i j, fun i j => mem_span_singleton.2 ?_⟩
  have := map_dvd (Int.castRingHom A) ((ZMod.intCast_zmod_eq_zero_iff_dvd (x i j - ZMod.cast (x i j : ZMod (p ^ k))) (p ^ k)).1 (by simp))
  simp only [Nat.cast_pow, map_pow, map_natCast, map_sub, eq_intCast] at this
  exact (dvd_add (h i j) this).trans (sub_add_sub_cancel _ _ _).dvd
variable (o : p ≠ 2) {a : AuxStruct76 n m R} (ok : a.AuxNs149 p H μ ⊤) {σ : W →+* W}
include o ok
omit aux_sym_4565
theorem aux_eq_lem_14666 {x} : aux_sym_7528 p H a φ x G → aux_sym_7528 p H a φ x G' → G = G' := fun ⟨_, t, e⟩ ⟨_, t', e'⟩ => by
  rw [e, e', ((aux_sym_6671.aux_sym_6522.aux_sym_3139 ok).aux_exists_lem_380 hp (aux_sym_6671.aux_sym_6522.of_prime_lem_49 hp o P) t.1).unique t t']
theorem aux_lem_9209 {x} (h : aux_sym_7528 p H a φ x G) (u : IsUnit (aux_decl_814 H μ G)) : IsUnit (aux_decl_814 H μ (a.G.map x)) := by
  obtain ⟨Y, t, rfl⟩ := h
  have c : aux_sym_7783 p 1 Y 1 := fun i j => mem_span_singleton.2
    ((pow_one (p : A)).symm ▸ ((aux_sym_6671.aux_sym_6522.aux_sym_3139 ok).aux_lem_20795 hp (aux_sym_6671.aux_sym_6522.of_prime_lem_49 hp o P) t.1 t).2 i j)
  refine aux_lem_11361 P.2 u (pow_one (p : A) ▸ mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_))
  rw [← eq_of_ring_hom_lem_158, ← eq_of_ring_hom_lem_158]
  exact congrArg _ (aux_iff_lem_1207.1 (aux_lem_28918 (aux_lem_21491 (one_mul _).symm) (aux_sym_7422 _ (aux_lem_28225 c))))
theorem of_ring_hom_lem_234 (I : aux_sym_4592 p H μ σ k a U) {z : U.S →+* A} (h : aux_sym_7528 p H a φ (z.comp I.x) G) (e : z.comp I.c.φ = φ.comp z) :
    AuxNs4985 φ G (I.c.G.map z) (I.e.map z) :=
  let ⟨_, b, c⟩ := I.fr.2.2.2
  aux_eq_lem_14666 hp P o ok (aux_lem_18129 b e) h ▸ of_ring_hom_lem_214 c e

end aux_sym_6671.aux_sym_6390.AuxNs3383
