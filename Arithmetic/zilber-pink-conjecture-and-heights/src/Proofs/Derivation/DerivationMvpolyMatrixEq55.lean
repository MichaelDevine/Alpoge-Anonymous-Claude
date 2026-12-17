import Proofs.Derivation.DerivationMatrixDet46

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_10278
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424
open aux_sym_6671.aux_sym_6522 (AuxNs4585 aux_sym_3139 of_ideal_ring_hom_lem_14 aux_lem_4758 of_ring_hom_lem_98 aux_le_lem of_prime_lem_49 aux_lem_8855 aux_sym_9612 eq_zero_of_ideal_lem_4)
open aux_sym_7836 (AuxNs4060)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ Λ' : aux_sym_5566.AuxStruct24 l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : AuxStruct76 n m R} {b : AuxStruct76 n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : aux_sym_5046 n A}
  {Z Z' : aux_sym_3583 n A}

variable {U V : aux_sym_8950 p W m} {σ : W →+* W}
local notation "mk" => Ideal.Quotient.mk
theorem ring_hom_eq_of_ideal_prime_lem (el : aux_sym_8539) (hp : p.Prime) (U : aux_sym_8950 p W m) {I : Ideal B} (c : IsAdicComplete I B) (u : (p : B) ∈ I) (w : W →+* B)
    (τ : Fin m → B) (y : U.S →+* B ⧸ I) (h1 : ∀ a, y (U.j a) = mk I (w a)) (h2 : ∀ i, y (U.t i) = mk I (τ i)) :
    ∃! y' : U.S →+* B, (∀ f, mk I (y' f) = y f) ∧ y'.comp U.j = w ∧ ∀ i, y' (U.t i) = τ i :=
  (existsUnique_congr fun _ => and_congr RingHom.ext_iff ⟨fun e => ⟨RingHom.ext fun a => by simpa using RingHom.congr_fun e (.C a),
    fun i => by simpa using RingHom.congr_fun e (.X i)⟩, fun e => MvPolynomial.ringHom_ext
      (fun a => by simpa using RingHom.congr_fun e.1 a) fun i => by simpa using e.2 i⟩).1 (el p _ _ B _ hp U.pad U.aux_sym_4369 I c u
    (MvPolynomial.eval₂Hom w τ) y (MvPolynomial.ringHom_ext (by simpa using h1) (by simpa using h2)))
theorem aux_lem_14558 (el : aux_sym_8539) (w : aux_sym_4396 p W) (U : aux_sym_8950 p W m) : aux_sym_9612 p U.t := fun B _ I c u x τ h => by
  obtain ⟨y, ⟨a, -, d⟩, un⟩ := ring_hom_eq_of_ideal_prime_lem el w.1 U c u (x.comp U.j) τ ((mk I).comp x) (fun _ => rfl) fun i =>
    (Ideal.Quotient.eq.2 (h i)).symm
  exact ⟨y, ⟨fun f => Ideal.Quotient.eq.1 (a f), d⟩, fun y' e =>
    un y' ⟨fun f => Ideal.Quotient.eq.2 (e.1 f), aux_sym_8770 u (aux_exists_lem_571 w) fun f => e.1 _, e.2⟩⟩
theorem ring_hom_eq_of_prime_lem (el : aux_sym_8539) (hp : p.Prime) (U : aux_sym_8950 p W m) (aux_sym_4565 : Lift p σ) (τ : Fin m → U.S) (h : ∀ i, τ i - U.t i ^ p ∈ aux_sym_6695 p U.S) :
    ∃ φ : U.S →+* U.S, Lift p φ ∧ φ.comp U.j = U.j.comp σ ∧ ∀ i, φ (U.t i) = τ i := by
  obtain ⟨y, e⟩ : ∃ y : U.S →+* U.S ⧸ aux_sym_6695 p U.S, ∀ f, y f = mk _ (f ^ p) := ⟨⟨⟨⟨fun f => mk _ (f ^ p), by simp⟩, fun a b => by
    simp [mul_pow]⟩, by simp [hp.ne_zero], fun a b => by
      obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp a b
      show mk _ _ = mk _ _ + mk _ _
      rw [← map_add, Ideal.Quotient.eq, e, add_sub_cancel_left, mem_span_singleton]
      try simp only [mul_assoc]
      exact dvd_mul_right _ _⟩, fun _ => rfl⟩
  obtain ⟨φ, ⟨a, b⟩, -⟩ := ring_hom_eq_of_ideal_prime_lem el hp U U.pad.2 (mem_span_singleton_self _) (U.j.comp σ) τ y (fun a => (e _).trans
    (Ideal.Quotient.eq.2 (by simpa using aux_le_lem U.j (aux_sym_4565 a))).symm) fun i => (e _).trans (Ideal.Quotient.eq.2 (h i)).symm
  exact ⟨φ, fun f => Ideal.Quotient.eq.1 ((a f).trans (e f)), b⟩
theorem sum_eq_lem_47 (dt : ∀ i j, a.d i (a.t j) = if i = j then 1 else 0) (v : Fin m → aux_sym_3583 n R) (i) : ∑ j, a.d i (a.t j) • v j = v i := by
  simp [dt]
theorem aux_eq_lem_11882 (d : aux_sym_10287 A) (v : aux_sym_3583 n A) : ad H.L A (d ∘ v) = (ad H.L A v).map d := by
  ext; simp [sum_eq_lem_148, mul_comm]
theorem aux_decl_554 {M : Type} [Ring M] {e a b s B C B' C' u v u' v' : M} (ha : a + e * B = B' * e) (hb : b + e * C = C' * e)
    (aux_sym_5336 : s + (b * B + e * u) = u' * e + B' * b) (aux_sym_5555 : s + (a * C + e * v) = v' * e + C' * a) (h : v - u = B * C - C * B) :
    (v' - u') * e = (B' * C' - C' * B') * e := by
  obtain rfl := eq_sub_of_add_eq ha
  obtain rfl := eq_sub_of_add_eq hb
  obtain rfl := eq_add_of_sub_eq h
  rw [sub_mul, ← sub_eq_iff_eq_add.2 aux_sym_5336, ← sub_eq_iff_eq_add.2 aux_sym_5555]; noncomm_ring
theorem aux_eq_lem_6956 (E : AuxStruct77 H μ A) (z : AuxNs1402 H μ Λ Z) (d : aux_sym_10287 A) : (ex H Z).map d = ad H.L A (d ∘ Z) * ex H Z := by
  have z' : AuxNs1402 H μ Λ (d ∘ Z) := fun i e => z i fun c => e ((congrArg d c).trans (map_zero d))
  have c : ad H.L A Z * ad H.L A (d ∘ Z) = ad H.L A (d ∘ Z) * ad H.L A Z := by rw [← sub_eq_zero, ← L.aux_eq_lem_5927, E.aux_sym_1303 z z', L.aux_eq_zero_lem_1359]
  have i : d (Ring.inverse 2) = 0 := by
    have := congrArg d E.aux_sym_105
    rw [d.map_one_eq_zero, mul_two, map_add] at this
    rw [← one_mul (d _), ← E.aux_sym_105, mul_assoc, two_mul, this, mul_zero]
  rw [ex, Matrix.map_add _ (map_add d), Matrix.map_add _ (map_add d), aux_lem_10019, Matrix.map_smul _ _ fun a => by simp [i], sq,
    aux_sym_6671.aux_sym_6522.aux_sym_10149.aux_eq_lem_12750, ← aux_eq_lem_11882, c, ← two_smul A, smul_smul, E.aux_sym_105, mul_add, mul_add, mul_smul_comm, E.aux_sym_9805 z' z z, smul_zero, add_zero,
    zero_add, mul_one, one_smul]
theorem aux_mem_lem_443 (E : AuxStruct77 H μ A) (z : AuxNs1402 H μ ⊤ Z) : ex H Z ∈ aux_sym_5566.G H ⊤ ⊤ := by
  have o : ∀ i, AuxNs1402 H μ ⊤ (Pi.single i (Z i)) := fun i j e => by
    obtain rfl : j = i := by_contra fun c => e (Pi.single_eq_of_ne c _)
    exact z j (by rwa [Pi.single_eq_same] at e)
  have o' : ∀ i, ex H (Pi.single i (Z i)) ∈ aux_sym_5566.G H ⊤ (⊤ : Subring A) := fun i => by
    by_cases c : Z i = 0
    · rw [c, Pi.single_zero, AuxStruct77.aux_eq_lem_5043]; exact one_mem _
    rw [show Pi.single i (Z i) = Z i • (Pi.single i 1 : aux_sym_3583 n A) by rw [← Pi.single_smul, smul_eq_mul, mul_one], ex, L.aux_sym_8511, smul_pow,
      smul_smul]
    exact aux_sym_5566.aux_sym_10.aux_mem_lem_2281 (aux_sym_5566.aux_sym_10.aux_sym_3209 (ν := μ) (by rw [(z i c).1]; norm_num)) trivial trivial
  have : ∀ s : Finset (Fin n), AuxNs1402 H μ ⊤ (∑ i ∈ s, Pi.single i (Z i)) ∧ ex H (∑ i ∈ s, Pi.single i (Z i)) ∈ aux_sym_5566.G H ⊤ (⊤ : Subring A) :=
    fun s => Finset.sum_induction _ (fun v => AuxNs1402 H μ ⊤ v ∧ ex H v ∈ aux_sym_5566.G H ⊤ (⊤ : Subring A)) (fun _ _ a b =>
      ⟨aux_sym_8288.add (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ (⊤ : aux_sym_5566.AuxStruct24 l)}) a.1 b.1, E.aux_lem_32162 a.1 b.1 ▸ mul_mem a.2 b.2⟩)
      ⟨fun _ e => (e rfl).elim, AuxStruct77.aux_eq_lem_5043 (H := H) (A := A) ▸ one_mem _⟩ fun i _ => ⟨o i, o' i⟩
  exact Finset.univ_sum_single Z ▸ (this _).2
theorem aux_lem_25171 (r : IsRegular (p : A)) (h : AuxNs6441 H μ (aux_sym_2935 p H μ A * g)) : AuxNs6441 H μ g := fun i j q =>
  (r.pow _).1 (((diagonal_mul _ _ _ _).symm.trans (h i j q)).trans (mul_zero _).symm)
theorem aux_lem_31963 (E : AuxStruct77 H μ A) (h : auxDef_3608 H Λ g) (f : AuxNs6441 H μ g) : IsUnit (aux_decl_406 H (-μ) g) :=
  nonsing_inv_nonsing_inv g (det_lem_27 h) ▸ E.aux_sym_191.of_det_lem_9 (aux_lem_28887 h) (by
    rw [neg_neg]; exact (isUnit_iff_isUnit_det _).1 (E.aux_lem_27439 (aux_lem_28887 h) (aux_lem_100 f (det_lem_27 h))))
theorem aux_sym_9828 (E : AuxStruct77 H μ A) (P : AuxNs4262 p A) (w : aux_sym_1456 p H μ ⊤ G) (f : AuxNs6441 H μ G) :
    ∃ Z u, AuxNs1402 H (-μ) ⊤ Z ∧ auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) u ∧ AuxNs4985 φ G (aux_sym_2935 p H μ A * u) (ex H Z) := by
  obtain ⟨k, g, aux_sym_5336, aux_sym_5555, g1, g2, c⟩ := E.aux_sym_156 P φ w (by
    obtain ⟨g, h, rfl⟩ := w
    exact det_eq_lem_82 (p := p) (g := g) ▸ (isUnit_iff_isUnit_det _).1 (aux_lem_31963 E h (aux_lem_25171 P.1 f)))
  obtain ⟨Z, ⟨z, aux_sym_7014⟩, -⟩ := E.aux_sym_191.aux_sym_7269 aux_sym_5336 (aux_lem_31963 E aux_sym_5336 aux_sym_5555)
  have hm := aux_sym_5807.2 ⟨aux_lem_31527 aux_sym_5336 (E.aux_sym_191.aux_lem_4144 z), aux_sym_3805 aux_sym_5555 (neg_neg μ ▸ (aux_lem_28595 (c := 0) P z).1), aux_sym_7014⟩
  have e : k * ex H Z * ex H (-Z) = k := by rw [mul_assoc, mul_eq_one_comm.1 (E.aux_sym_191.aux_eq_lem_14751 z), mul_one]
  generalize k * ex H Z = v at hm e
  rw [AuxNs4985] at c
  refine ⟨_, _, aux_sym_4380 z, aux_lem_31527 (aux_lem_28887 (of_ring_hom_lem_48 hm φ)) (aux_lem_31527 (aux_sym_5807.2 ⟨g1, aux_lem_25171 P.1 (of_det_lem_7 aux_sym_5555 (det_lem_27 aux_sym_5336).isRegular (c ▸ aux_sym_3805 (aux_decl_667 aux_sym_5555 φ) f)),
    g2⟩) hm), ?_⟩
  rw [AuxNs4985, ← mul_assoc, ← aux_eq_lem_9048 (aux_lem_28887 (of_ring_hom_lem_48 hm φ)), mul_assoc, mul_assoc, mul_assoc g, e, ← mul_assoc _ g, c, ← e, Matrix.map_mul,
    mul_assoc, nonsing_inv_mul_cancel_left _ _ (det_lem_27 (of_ring_hom_lem_48 hm φ))]
def aux_sym_68 (a : AuxStruct76 n m R) (x : R →+* A) (d : Fin m → aux_sym_10287 A) (φ : A →+* A) (G : aux_sym_5046 n A) : AuxStruct76 n m A :=
  ⟨fun i => x (a.t i), d, fun i => x ∘ a.A i, φ, G⟩
theorem AuxStruct224.pull (K : AuxStruct224 p H μ) (ok : a.AuxNs149 p H μ Λ) (P : AuxNs4262 p A) (aux_sym_4565 : Lift p φ) (aux_sym_4369 : aux_sym_9612 p fun i => x (a.t i)) {d : Fin m → aux_sym_10287 A}
    (dt : ∀ i j, d i (x (a.t j)) = if i = j then 1 else 0) (f : aux_sym_7528 p H a φ x G) : (aux_sym_68 a x d φ G).AuxNs149 p H μ Λ := by
  have := P.2
  have h : ∀ i f, d i (x f) = x (a.d i f) := fun i f => by
    rw [(aux_sym_3139 ok).aux_decl_49 (mem_span_singleton_self (p : A)) (d i) f]; simp [dt]
  refine ⟨⟨P, aux_sym_4565⟩, aux_sym_4369, dt, fun i c e => ok.sub i c fun z => e ((congrArg x z).trans (map_zero x)), fun i j c => ?_,
    ok.aux_sym_1211.imp fun e u => ?_, fun i => ?_, (K.wn ok P aux_sym_4565 f).1⟩
  · show d i (x _) - d j (x _) = (ad H.L A (x ∘ _) *ᵥ (x ∘ _)) c
    rw [h, h, ← map_sub, ok.aux_sym_7285, aux_eq_lem_10227, aux_eq_lem_1058]; rfl
  · have := u.map x
    rw [RingHom.map_det] at this; exact this
  · rw [← sum_eq_lem_47 (a := aux_sym_68 a x d φ G) dt (aux_sym_68 a x d φ G).A i]; exact (K.wn ok P aux_sym_4565 f).2 _
variable (H) in
def aux_sym_157 (a : AuxStruct76 n m R) (Z : aux_sym_3583 n R) (G : aux_sym_5046 n R) : AuxStruct76 n m R := ⟨a.t, a.d, fun i => ex H Z *ᵥ a.A i + a.d i ∘ Z, a.φ, G⟩
theorem aux_sym_156 {a : AuxStruct76 n m A} (E : AuxStruct77 H μ A) (ok : a.AuxNs149 p H μ ⊤) (z : AuxNs1402 H (-μ) ⊤ Z) (w : aux_sym_1456 p H μ ⊤ G) (c : AuxNs4985 a.φ a.G G (ex H Z)) :
    (aux_sym_157 H a Z G).AuxNs149 p H μ ⊤ ∧ ∀ d, derivationRingHomSumDef H a (aux_sym_157 H a Z G) d (.id A) (.id A) (ex H Z) := by
  have := ok.pad.1.2
  have u := E.aux_sym_191.aux_eq_lem_14751 z
  have h : ∀ i, (ex H Z).map (a.d i) + ex H Z * ad H.L A (a.A i) = ad H.L A ((aux_sym_157 H a Z G).A i) * ex H Z := fun i => by
    rw [aux_eq_lem_6956 E.aux_sym_191 z, (E.aux_sym_191.aux_lem_4144 z).1.2, ← add_mul, ← L.aux_sym_5935, add_comm]; rfl
  have fl : ∀ (x : A →+* A) d, derivationRingHomSumDef H a (aux_sym_157 H a Z G) d x x ((ex H Z).map x) := fun x =>
    (aux_sym_3139 ok).aux_lem_31348 (η := .id A) (mem_span_singleton_self (p : A)) fun i => by
      show _ + _ * ad _ _ (∑ j, a.d i (a.t j) • a.A j) = ad _ _ (∑ j, a.d i (a.t j) • (aux_sym_157 H a Z G).A j) * _
      rw [sum_eq_lem_47 ok.dt, sum_eq_lem_47 ok.dt, h]
  have cm : ∀ i j, ((ex H Z).map (a.d i)).map (a.d j) = ((ex H Z).map (a.d j)).map (a.d i) := fun i j => Matrix.ext fun b c =>
    sub_eq_zero.1 (((aux_sym_3139 ok).aux_decl_49 (x := .id A) (mem_span_singleton_self (p : A)) ⁅a.d j, a.d i⁆ _).trans (by
      simp [Derivation.commutator_apply, ok.dt, apply_ite (a.d _)]))
  have aux_sym_6690 : ∀ i j, a.d i ∘ (aux_sym_157 H a Z G).A j - a.d j ∘ (aux_sym_157 H a Z G).A i = ad H.L A ((aux_sym_157 H a Z G).A i) *ᵥ (aux_sym_157 H a Z G).A j := fun i j => by
    have k := fun i j => congrArg (·.map (a.d j)) (h i)
    simp only [Matrix.map_add _ (map_add (a.d _)), aux_sym_6671.aux_sym_6522.aux_sym_10149.aux_eq_lem_12750] at k
    refine E.inj ((E.aux_sym_191.aux_lem_4144 z).1.1.mul_right_cancel ?_)
    rw [L.aux_sym_6328, aux_eq_lem_11882, aux_eq_lem_11882, L.aux_eq_lem_5927]
    exact aux_decl_554 (h i) (h j) (k i j) (cm j i ▸ k j i) (by
      rw [← aux_eq_lem_11882, ← aux_eq_lem_11882, ← L.aux_sym_6328, ← L.aux_eq_lem_5927]; exact congrArg _ (funext (ok.aux_sym_7285 i j)))
  have aux_sym_1211 : ∀ i c, H.wt c ⬝ᵥ μ = -1 → (aux_sym_157 H a Z G).A i c = a.A i c := fun i c q => by
    show (ex H Z *ᵥ a.A i) c + a.d i (Z c) = _
    rw [show Z c = 0 from by_contra fun e => by
      have := (z c e).1
      rw [dotProduct_neg] at this; omega, map_zero, add_zero, ← add_sub_cancel 1 (ex H Z), add_mulVec, one_mulVec, Pi.add_apply,
      add_eq_left]
    refine Finset.sum_eq_zero (s := .univ) (f := fun j => (ex H Z - 1) c j * a.A i j) fun j _ =>
      mul_eq_zero_of_left (zero_dvd_iff.1 ((aux_lem_28595 ok.pad.1 z).2 c j ?_)) _
    have := abs_le.1 (E.w j)
    rw [dotProduct_neg, dotProduct_neg]; omega
  refine ⟨⟨ok.pad, ok.aux_sym_4369, ok.dt, fun _ _ _ => trivial, fun i j => congrFun (aux_sym_6690 i j), ok.aux_sym_1211.imp fun e q => by
    simpa only [fun i j => aux_sym_1211 i (e j).1 (e j).2.1] using q, fun i => ?_, w⟩, fl _⟩
  have := aux_lem_4758 (aux_lem_9328 (g := ex H Z) (fl (.id A) _) u) (aux_lem_4758 (aux_lem_8855 ok i) (fl a.φ _))
  rw [← show _ = _ from c, mul_assoc, mul_eq_one_comm.1 u, mul_one] at this
  rw [← sum_eq_lem_47 ok.dt (aux_sym_157 H a Z G).A i]; exact this

namespace AuxStruct224
variable (K : AuxStruct224 p H μ) (ok : a.AuxNs149 p H μ ⊤)
include K ok
theorem aux_lem_11640 (I : aux_sym_4592 p H μ σ k a U) (z : U.S →+* A) (P : AuxNs4262 p A) (aux_sym_4565 : Lift p φ) (f : aux_sym_7528 p H a φ (z.comp I.x) G) :
    AuxNs6441 H μ G ↔ z.comp I.c.φ = φ.comp z := by
  have := P.2
  obtain ⟨⟨e1, -⟩, e2, -, G₀, aux_sym_1305, c⟩ := I.fr
  obtain ⟨o, -, u, u1, -, aux_sym_8753⟩ := I.ok
  have aux_sym_6713 : AuxNs6441 H μ (G₀.map z) := by
    have d := det_lem_27 (of_ring_hom_lem_48 (aux_decl_274 e1) I.c.φ)
    rw [← nonsing_inv_mul_cancel_left _ G₀ d, ← show _ = _ from c, aux_sym_8753]
    exact aux_decl_667 (aux_sym_3805 (aux_lem_100 (aux_decl_667 e2 _) d) (aux_sym_3805 (aux_sym_3805 (aux_lem_29681 _) (aux_sym_5807.1 u1).2.1) e2)) z
  refine ⟨fun h => ?_, fun e => (K.exists_of_ring_hom_lem ok P aux_sym_4565 _).unique (of_ring_hom_lem_8 aux_sym_1305 z e.symm) f ▸ aux_sym_6713⟩
  have r := aux_sym_5810 P.1 ((K.aux_sym_1573 P).aux_lem_18806 (of_ring_hom_lem_53 (K.wn ok U.pad o.pad.2 aux_sym_1305).1 z))
  have aux_sym_5355 := of_ring_hom_lem_98 (x := z) aux_sym_4565 o.pad.2
  obtain ⟨Y, t, -⟩ := K.aux_exists_lem_380 ok P (x := (z.comp I.c.φ).comp I.x) (x' := (φ.comp z).comp I.x) fun f => aux_sym_5355 _
  obtain ⟨aux_sym_3415, t0, rfl⟩ := aux_sym_1305
  obtain rfl : Y * (aux_sym_3415 * a.G.map I.x).map z = G := (K.exists_of_ring_hom_lem ok P aux_sym_4565 _).unique ⟨_, K.aux_sym_7843 ok P (of_ideal_ring_hom_lem_14 z (aux_le_lem z) t0) t, by
    rw [Matrix.map_mul, mul_assoc]; rfl⟩ f
  have q := K.aux_sym_7426 (Z := 0) ok P (fun _ e => (e rfl).elim) ((z.comp I.c.φ).comp I.x)
  simp only [smul_zero, AuxStruct77.aux_eq_lem_5043, mul_one] at q
  have q := q.unique ⟨t.1, Y, t, of_det_lem_7 aux_sym_6713 r h⟩ ⟨(K.of_ring_hom_lem_28 ok P _).1, 1, K.of_ring_hom_lem_28 ok P _, aux_lem_29681 _⟩
  exact (aux_sym_9612.ext o.aux_sym_4369 (mem_span_singleton_self _) aux_sym_5355 fun i => by
    rw [(I.aux_sym_6249 i).2, ← (I.aux_sym_6249 i).1]; exact RingHom.congr_fun q _).symm
variable (el : aux_sym_8539) (aux_sym_4847 : mvpolyDetRingHomDef) (w : aux_sym_4396 p W) (aux_sym_4565 : Lift p σ)
include el aux_sym_4847 w aux_sym_4565
theorem aux_sym_4115 (x : R →+* U.S) (aux_sym_6249 : ∀ i, x (a.t i) = U.t i) (u : IsUnit (aux_decl_814 H μ (a.G.map x))) :
    ∃ I : aux_sym_4592 p H μ σ 0 a U, I.x = x := by
  have P := U.pad
  have E := K.aux_sym_1573 P
  have := P.2
  obtain ⟨g, g1, g2⟩ := of_ring_hom_lem_53 ok.wn x
  obtain ⟨Z, ⟨z, aux_sym_7014⟩, -⟩ := E.aux_sym_7269 (aux_lem_28887 g1) (E.of_det_lem_9 g1 (by rwa [g2, det_eq_lem_82] at u))
  obtain ⟨x', ⟨aux_sym_5355, Y, t, aux_sym_2778⟩, -⟩ := K.aux_sym_7426 ok P z (x.comp a.φ)
  obtain ⟨φ, f1, f2, aux_sym_2616⟩ := ring_hom_eq_of_prime_lem el K.hp U aux_sym_4565 (fun i => x' (a.t i)) fun i => by
    simpa [aux_sym_6249] using add_mem (aux_sym_5355 (a.t i)) (Ideal.mem_comap.1 (aux_le_lem x (ok.pad.2 (a.t i))))
  obtain rfl : φ.comp x = x' := aux_sym_9612.ext ok.aux_sym_4369 (mem_span_singleton_self (p : U.S)) (fun f => by
    simpa using sub_mem (of_ring_hom_lem_98 (x := x) f1 ok.pad.2 f) (aux_sym_5355 f)) fun i => (congrArg φ (aux_sym_6249 i)).trans (aux_sym_2616 i)
  have f : aux_sym_7528 p H a φ x (Y * a.G.map x) := ⟨Y, t, rfl⟩
  have aux_sym_6904 : AuxNs6441 H μ (Y * a.G.map x) := of_det_lem_7 aux_sym_7014 (det_lem_27 (aux_lem_31527 (aux_lem_28887 g1) (E.aux_lem_4144 z))).isRegular (by
    rw [g2, mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_lem_27 g1), E.aux_eq_lem_1038 z, ← mul_assoc]; exact aux_sym_3805 aux_sym_2778 (aux_lem_29681 _))
  obtain ⟨Z, v, z, v1, c⟩ := aux_sym_9828 (φ := φ) E P (K.wn ok P f1 f).1 aux_sym_6904
  obtain ⟨-, d, hd, -⟩ := aux_sym_4847 p W m U w
  obtain ⟨o, fl⟩ := aux_sym_156 E (K.pull ok P f1 ((funext aux_sym_6249).symm ▸ aux_lem_14558 el w U) (fun i j => (aux_sym_6249 j).symm ▸ (hd i).2 j) f) z
    ⟨_, (aux_sym_5807.1 v1).1, rfl⟩ c
  exact ⟨⟨x, _, ex H Z, fun i => ⟨aux_sym_6249 i, aux_sym_6249 i⟩, ⟨o, f2, v, v1, fun _ _ => mem_span_singleton.2 ((pow_zero (p : U.S)).symm ▸ one_dvd _),
    rfl⟩, ⟨(E.aux_sym_191.aux_lem_4144 z).1, fun _ _ s => E.aux_eq_lem_8174 s Z ▸ aux_mem_lem_443 (E.aux_sym_191.map s) fun i e => z i fun q =>
      e ((congrArg s q).trans (map_zero s))⟩, neg_neg μ ▸ (aux_lem_28595 (c := 0) P z).1, fl, _, f, c⟩, rfl⟩
omit ok in
theorem aux_sym_6189 (I : aux_sym_4592 p H μ σ k a U) (V : aux_sym_8950 p W m) (π : U.S →+* V.S) (h : aux_sym_10576 U V π) : ∃ I', I.AuxNs1905 I' π := by
  have := V.pad.2
  obtain ⟨⟨e1, e0⟩, e2, fl, G₀, aux_sym_1305, c⟩ := I.fr
  obtain ⟨o, -, u, u1, u0, aux_sym_8753⟩ := I.ok
  have aux_sym_6249 := fun i => (congrArg π (I.aux_sym_6249 i).2).trans (h.2 i)
  obtain ⟨φ, f1, f2, aux_sym_2616⟩ := ring_hom_eq_of_prime_lem el K.hp V aux_sym_4565 (fun i => π (I.c.φ (I.c.t i))) fun i => by
    simpa [aux_sym_6249] using aux_le_lem π (o.pad.2 (I.c.t i))
  have e : φ.comp π = π.comp I.c.φ := aux_sym_9612.ext o.aux_sym_4369 (mem_span_singleton_self _) (of_ring_hom_lem_98 f1 o.pad.2) fun i =>
    (congrArg φ (aux_sym_6249 i)).trans (aux_sym_2616 i)
  obtain ⟨-, d, hd, -⟩ := aux_sym_4847 p W m V w
  have h_step_12400 : ∀ δ, derivationRingHomSumDef H a I.c δ (π.comp I.x) π (I.e.map π) := fun δ => aux_lem_9328 ((aux_sym_3139 o).aux_lem_31348 (mem_span_singleton_self (p : V.S))
    (fun i => aux_lem_9328 (fl _) (nonsing_inv_mul _ (det_lem_27 (aux_decl_274 e1)))) δ) (by
      rw [← Matrix.map_mul, mul_nonsing_inv _ (det_lem_27 (aux_decl_274 e1)), Matrix.map_one _ (map_zero π) (map_one π)])
  exact ⟨⟨π.comp I.x, aux_sym_68 I.c π d φ (I.c.G.map π), I.e.map π, fun i => ⟨(congrArg π (I.aux_sym_6249 i).1).trans (h.2 i), aux_sym_6249 i⟩,
    ⟨K.pull o V.pad f1 ((funext aux_sym_6249).symm ▸ aux_lem_14558 el w V) (fun i j => (aux_sym_6249 j).symm ▸ (hd i).2 j) (K.aux_lem_33511 o V.pad e), f2, _, of_ring_hom_lem_48 u1 π,
      of_ring_hom_lem_183 u0 π, show I.c.G.map π = _ by rw [aux_sym_8753, Matrix.map_mul, eq_of_ring_hom_lem_222]⟩, ⟨(of_ring_hom_lem_48 (aux_decl_274 e1) π).1, fun F _ s => e0 F (s.comp π)⟩,
    aux_decl_667 e2 π, h_step_12400, _, of_ring_hom_lem_8 aux_sym_1305 π e, aux_decl_902 c π e⟩, h, rfl, rfl, e, rfl, fun _ => rfl⟩
end AuxStruct224
theorem aux_sym_5134 (el : aux_sym_8539) (aux_sym_4847 : mvpolyDetRingHomDef) : ringHomDef_172 := aux_sym_6218 fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ e _ _ w aux_sym_4565 => by
  subst e
  exact ⟨K.aux_sym_4115 ok el aux_sym_4847 w aux_sym_4565, fun _ I => ⟨K.aux_sym_6189 el aux_sym_4847 w aux_sym_4565 I, fun _ _ _ z _ => K.aux_lem_11640 ok I z⟩⟩

end aux_sym_6671.aux_sym_6390.aux_sym_10278
