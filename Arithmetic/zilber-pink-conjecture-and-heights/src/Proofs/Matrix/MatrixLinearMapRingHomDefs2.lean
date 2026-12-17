import Proofs.Matrix.MatrixLinearMapLocalRing2
import Proofs.IntermediateField.IntermediateFieldPolyMatrixDefs2
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.AuxNs3190
open Matrix aux_sym_6671.L aux_sym_10
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {Λ Λ' : AuxStruct24 l} {ν μ ρ q q' : Fin l → ℤ}
section
variable {R : Type} [CommRing R] {A : Subring R} {g g' : aux_sym_5046 n R} {ϖ : Rˣ}
variable (H R) in
structure aux_sym_2617 : Prop where
  x : aux_sym_8465 H R
  d : AuxNs1249 H R
theorem aux_sym_2617.map (γ : aux_sym_2617 H R) {R' : Type} [CommRing R'] (φ : R →+* R') : aux_sym_2617 H R' := ⟨γ.x.map φ, γ.d.map φ⟩
theorem aux_sym_2617.top (γ : aux_sym_2617 H R) : aux_sym_2617 H (⊤ : Subring R) := γ.map (Subring.topEquiv (R := R)).symm.toRingHom
theorem aux_mem_lem_1216 (h : g ∈ T H A) : g ∈ T H ⊤ := let ⟨u, _, e⟩ := aux_sym_5469.1 h; e ▸ aux_sym_10577 u
theorem aux_sym_5286 : H.aux_sym_9569 0 ϖ = 1 := by simp [AuxNs4060.aux_sym_9569]
theorem aux_eq_lem_9752 (ν) (ϖ : Rˣ) : H.aux_sym_9569 (-ν) ϖ * H.aux_sym_9569 ν ϖ = 1 := mul_eq_one_comm.1 (aux_eq_lem_1721 ν ϖ)
theorem aux_eq_lem_735 (a b : Fin l → ℤ) (g : aux_sym_5046 n R) (i j) :
    (H.aux_sym_9569 a ϖ * g * H.aux_sym_9569 b ϖ) i j = g i j * (ϖ ^ (H.wt i ⬝ᵥ a + H.wt j ⬝ᵥ b)).1 := by
  rw [AuxNs4060.aux_sym_9569, AuxNs4060.aux_sym_9569, mul_diagonal, diagonal_mul, _root_.zpow_add, Units.val_mul]
  ring
theorem aux_mem_lem_1243 {Ψ} (h : g ∈ U H ⊤ Ψ) : H.aux_sym_9569 (-ν) ϖ * g * H.aux_sym_9569 ν ϖ ∈ U H ⊤ Ψ := by
  obtain ⟨y, a, b⟩ := aux_eq_lem_13333 (subring_mem_lem_12 (-ν) ϖ) h
  rwa [b, mul_assoc, aux_eq_lem_9752, mul_one]
theorem aux_lem_361 (δ : AuxNs1249 H R) {u s u' a t a' : aux_sym_5046 n R} (h1 : u ∈ aux_sym_10408 H Λ ⊤ (-ρ)) (hm : aux_sym_10576 H.L s)
    (h0 : s * aux_sym_1158 H R 0 = aux_sym_1158 H R 0 * s * aux_sym_1158 H R 0) (h3 : u' ∈ aux_sym_10408 H Λ ⊤ ρ) (aux_sym_5336 : a ∈ aux_sym_10408 H Λ ⊤ (-ρ)) (aux_sym_5555 : t ∈ T H ⊤)
    (aux_sym_3657 : a' ∈ aux_sym_10408 H Λ ⊤ ρ) (e : u * s * u' = a * t * a') : u = a ∧ s = t ∧ u' = a' := by
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := aux_lem_11867 δ.toAuxStruct77 aux_sym_5336
  obtain ⟨c, c1, c2⟩ := aux_lem_11867 δ.toAuxStruct77 h3
  have f : b * u * s = t * (a' * c) := by
    rw [← mul_one (b * u * s), ← c2, ← mul_assoc, mul_assoc b, mul_assoc b, e, ← mul_assoc, ← mul_assoc,
      mul_eq_one_comm.1 aux_sym_6691, one_mul, mul_assoc]
  obtain rfl := δ.aux_sym_1626 hm h0 (aux_sym_10.aux_lem_7219 (Λ := Λ) aux_sym_5555) (aux_lem_4425 aux_sym_5555) (mul_mem aux_sym_8407 h1) (mul_mem aux_sym_3657 c1) f
  obtain ⟨y, aux_sym_2778, y2⟩ := aux_eq_lem_13333 aux_sym_5555 (mul_mem aux_sym_3657 c1)
  have us : IsUnit s := (aux_sym_10.aux_lem_10361 aux_sym_5555).elim fun _ h => IsUnit.of_mul_eq_one _ h.2
  obtain rfl : u = a := by
    rw [← one_mul u, ← aux_sym_6691, mul_assoc, aux_eq_lem_11085 δ.toAuxStruct77 (us.mul_right_cancel (f.trans y2) ▸ aux_sym_2778) (mul_mem aux_sym_8407 h1), mul_one]
  exact ⟨rfl, rfl, ((IsUnit.of_mul_eq_one _ aux_sym_6691).mul us).mul_left_cancel e⟩
theorem aux_sym_10292 (γ : AuxStruct77 H R) (r : aux_sym_7723 H Λ ρ) (h : g ∈ aux_sym_10408 H Λ ⊤ ν) : ∃ u ∈ aux_sym_10408 H Λ ⊤ (-ρ), ∃ u' ∈ aux_sym_10408 H Λ ⊤ ρ, g = u * u' := by
  obtain ⟨s, a, -, b⟩ := aux_sym_6499 (H := H) (aux_sym_326 Λ ν 0 ∩ {v | 0 < v ⬝ᵥ -ρ})
  obtain ⟨s', a', -, b'⟩ := aux_sym_6499 (H := H) (aux_sym_326 Λ ν 0 ∩ {v | 0 < v ⬝ᵥ ρ})
  obtain ⟨y, ⟨-, rfl⟩, -⟩ := γ.aux_sym_110 (aux_mem_lem_19 Λ) (s := s ++ s') (a.append a' fun i c c' => by
    have c1 : 0 < H.wt i ⬝ᵥ -ρ := ((b i).1 c).2
    have c2 : 0 < H.wt i ⬝ᵥ ρ := ((b' i).1 c').2
    rw [dotProduct_neg] at c1
    omega) (fun i => by
      rw [List.mem_append, b, b']
      refine ⟨fun c => c.elim And.left And.left, fun c => (r i (aux_ne_zero_lem_181 c) c.1).lt_or_gt.imp (fun d => ⟨c, ?_⟩) fun d => ⟨c, d⟩⟩
      rwa [Set.mem_setOf, dotProduct_neg, neg_pos]) ((aux_sym_4018 γ).1 h)
  exact ⟨F H s y, aux_mem_lem_742 fun i c => aux_mem_lem_2095 ((b i).1 c).1.1 ((b i).1 c).2 trivial, F H s' y,
    aux_mem_lem_742 fun i c => aux_mem_lem_2095 ((b' i).1 c).1.1 ((b' i).1 c).2 trivial, by simp [F]⟩
theorem aux_eq_lem_12331 (γ : AuxStruct77 H R) (σ : Std H) {Z : Set (aux_sym_5046 n R)} (aux_sym_5944 : ∀ i j, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i + H.wt j = 0 → ∀ a,
    ∀ z ∈ Z, ∃ b, ∃ z' ∈ Z, x H i a * z = x H j b * z') (r : aux_sym_7723 H Λ μ) (h : g ∈ U H ⊤ Λ) (h' : g' ∈ Z) :
    ∃ u ∈ aux_sym_10408 H Λ ⊤ μ, ∃ z ∈ Z, g * g' = u * z := by
  have := aux_lem_13099 (P := fun g => ∀ u ∈ aux_sym_10408 H Λ (⊤ : Subring R) μ, ∀ z ∈ Z, ∃ u' ∈ aux_sym_10408 H Λ (⊤ : Subring R) μ, ∃ z' ∈ Z,
      g * (u * z) = u' * z')
    (fun u a z b => ⟨u, a, z, b, one_mul _⟩) (fun i a b c _ u d z f => ?_) (fun a b pa pb u d z f => ?_) h 1 (one_mem _) g' h'
  · rwa [one_mul] at this
  · by_cases k : 0 < H.wt i ⬝ᵥ μ
    · exact ⟨_, mul_mem (aux_mem_lem_2095 (Λ := Λ) b k trivial) d, z, f, (mul_assoc _ _ _).symm⟩
    obtain ⟨u1, p1, aux_sym_7014, p2, aux_sym_838⟩ := AuxNs225 γ σ aux_sym_5944 r.aux_sym_191 r d f
    rw [aux_sym_838, ← mul_assoc]
    exact AuxNs225 γ σ aux_sym_5944 r r.aux_sym_191 (mul_mem (aux_mem_lem_2095 (Λ := Λ) b (by have := r i a b; rw [dotProduct_neg]; omega) trivial) p1) p2
  · obtain ⟨u1, p1, aux_sym_7014, p2, aux_sym_838⟩ := pb u d z f
    rw [mul_assoc, aux_sym_838]
    exact pa u1 p1 aux_sym_7014 p2
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem aux_sym_3133 (g : aux_sym_5046 n R) (y) : φ.mapMatrix (ad H.L R (g *ᵥ y) * g) = ad H.L R' (g.map φ *ᵥ fun i => φ (y i)) * g.map φ := by
  rw [map_mul, aux_sym_10.aux_eq_lem_10227]
  exact congrArg (ad H.L R' · * _) (funext fun i => φ.map_mulVec g y i)
theorem aux_lem_14785 (i : Function.Injective φ) (h : aux_sym_10576 H.L (g.map φ)) : aux_sym_10576 H.L g := fun y => map_injective i
  (show φ.mapMatrix _ = φ.mapMatrix _ by rw [aux_sym_3133, ← h, map_mul, aux_sym_10.aux_eq_lem_10227]; rfl)
theorem aux_lem_17201 (h : aux_sym_10576 H.L g) : aux_sym_10576 H.L (g.map φ) := aux_lem_1673 fun i => by
  have := (congrArg φ.mapMatrix (h (Pi.single i 1))).trans (aux_sym_3133 φ g _)
  rwa [map_mul, aux_sym_10.aux_eq_lem_10227, show (fun j => φ ((Pi.single i 1 : aux_sym_3583 n R) j)) = Pi.single i 1 from
    funext fun j => by by_cases e : j = i <;> simp [e]] at this
variable (H Λ A ϖ) in
def AuxStruct224 (g : aux_sym_5046 n R) (q : Fin l → ℤ) : Prop := ∃ e ∈ U H ⊤ Λ, ∃ t ∈ T H A, g = e * (t * H.aux_sym_9569 q ϖ)
theorem AuxStruct224.mul (h : AuxStruct224 H Λ A ϖ g q) (h' : AuxStruct224 H Λ A ϖ g' q') : AuxStruct224 H Λ A ϖ (g * g') (q + q') := by
  obtain ⟨⟨e, a, t, b, rfl⟩, e', a', t', b', rfl⟩ := And.intro h h'
  obtain ⟨y, c, d⟩ := aux_eq_lem_13333 (mul_mem (aux_mem_lem_1216 b) (subring_mem_lem_12 q ϖ)) a'
  refine ⟨_, mul_mem a c, _, mul_mem b b', ?_⟩
  rw [mul_assoc, ← mul_assoc _ e', d, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc _ t',
    aux_eq_lem_8977 (subring_mem_lem_12 q ϖ) (aux_mem_lem_1216 b'), mul_assoc, aux_lem_19528]
theorem AuxStruct224.aux_sym_9569 (q) : AuxStruct224 H Λ A ϖ (H.aux_sym_9569 q ϖ) q := ⟨1, one_mem _, 1, one_mem _, by simp⟩
theorem AuxStruct224.U (h : g ∈ U H ⊤ Λ) : AuxStruct224 H Λ A ϖ g 0 := ⟨g, h, 1, one_mem _, by simp [aux_sym_5286]⟩
theorem AuxStruct224.aux_sym_10408 (h : g ∈ aux_sym_10408 H Λ ⊤ ν) : AuxStruct224 H Λ A ϖ g 0 := .U (aux_sym_10.aux_lem_11908 h fun _ _ a => a.1)
theorem AuxStruct224.aux_lem_2609 (h : AuxStruct224 H Λ A ϖ g 0) (h' : AuxStruct224 H Λ A ϖ g' q) : AuxStruct224 H Λ A ϖ (g * g') q := zero_add q ▸ h.mul h'
theorem AuxStruct224.aux_lem_12219 (h : AuxStruct224 H Λ A ϖ g q) (h' : AuxStruct224 H Λ A ϖ g' 0) : AuxStruct224 H Λ A ϖ (g * g') q := add_zero q ▸ h.mul h'
theorem AuxStruct224.G (h : g ∈ G H Λ A) : AuxStruct224 H Λ A ϖ g 0 := aux_sym_10.aux_lem_28196 (P := (AuxStruct224 H Λ A ϖ · 0))
  (fun u a => ⟨1, one_mem _, _, aux_sym_5469.2 ⟨u, a, rfl⟩, by simp [aux_sym_5286]⟩) (fun _ a b _ _ => .U (aux_sym_10.aux_mem_lem_1901 a b trivial))
  (fun _ _ => .aux_lem_2609) h
theorem AuxStruct224.aux_sym_208 (h : AuxStruct224 H Λ A ϖ g q) : g ∈ aux_sym_5566.G H Λ ⊤ :=
  let ⟨_, a, _, b, e⟩ := h; e ▸ mul_mem (aux_le_lem_6528 a) (aux_sym_10.aux_lem_7219 (mul_mem (aux_mem_lem_1216 b) (subring_mem_lem_12 q ϖ)))
theorem AuxStruct224.aux_decl_130 (γ : AuxStruct77 H R) (h : AuxStruct224 H Λ A ϖ g q) (e : g * g' = 1) : AuxStruct224 H Λ A ϖ g' (-q) := by
  obtain ⟨u, a, t, b, rfl⟩ := h
  obtain ⟨u', a', f⟩ := aux_lem_11867 γ a
  obtain ⟨t', b', f'⟩ := aux_sym_10.aux_lem_10361 b
  rw [left_inv_eq_right_inv (mul_eq_one_comm.1 e) (aux_eq_lem_16063 f (aux_eq_lem_16063 f' (aux_eq_lem_1721 q ϖ)))]
  exact ((AuxStruct224.aux_sym_9569 _).aux_lem_12219 (.G (aux_sym_10.aux_lem_7219 b'))).aux_lem_12219 (.U a')
theorem AuxStruct224.mono (h : AuxStruct224 H Λ A ϖ g q) (k : ∀ i, H.wt i ∈ Λ → H.wt i ∈ Λ') : AuxStruct224 H Λ' A ϖ g q :=
  let ⟨u, a, b⟩ := h; ⟨u, aux_sym_10.aux_lem_11908 a fun i _ => k i, b⟩
theorem aux_mem_lem_1132 (h : g ∈ G H Λ A) (k : ∀ i, H.wt i ∈ Λ → H.wt i ∈ Λ') : g ∈ G H Λ' A :=
  (sup_le_sup_left (aux_sym_5566.aux_lem_11908 fun i _ => k i) _ : T H A ⊔ U H A Λ ≤ T H A ⊔ U H A Λ') h
theorem mem_of_subring_lem_20 {A' : Subring R'} (k : ∀ a ∈ A, φ a ∈ A') (h : g ∈ T H A) : g.map φ ∈ T H A' :=
  aux_sym_10381 (M := (T H A').comap (φ.mapMatrix : aux_sym_5046 n R →+* aux_sym_5046 n R')) (fun ν u p q => show φ.mapMatrix _ ∈ T H A' from
    aux_sym_10593 φ ν u ▸ aux_mem_lem_1549 ν (k _ p) (k _ q)) h
theorem AuxStruct224.map (h2 : IsUnit (2 : R)) {A' : Subring R'} (k : ∀ a ∈ A, φ a ∈ A') (h : AuxStruct224 H Λ A ϖ g q) :
    AuxStruct224 H Λ A' (Units.map φ ϖ) (g.map φ) q := by
  obtain ⟨u, a, t, b, rfl⟩ := h
  exact ⟨_, mem_of_ring_hom_lem_22 φ h2 a, _, mem_of_subring_lem_20 φ k b, by rw [Matrix.map_mul, Matrix.map_mul, ← aux_sym_10593]; rfl⟩
theorem AuxStruct224.aux_sym_256 {h_step_43885 : Rˣ} (h : AuxStruct224 H Λ A ϖ g 0) : AuxStruct224 H Λ A h_step_43885 g 0 := by simpa only [AuxStruct224, aux_sym_5286] using h
end
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {g g' b : aux_sym_5046 n K} (φ : aux_sym_10328 O ϖ)
include φ
theorem aux_eq_lem_5995 (h : g ∈ T H ⊤) : ∃ q, ∃ t ∈ T H O.toSubring, g = t * H.aux_sym_9569 q ϖ := by
  obtain ⟨v, -, rfl⟩ := aux_sym_5469.1 h
  choose ν ε a b using fun s => φ.fac (v s)
  exact ⟨ν, _, aux_sym_5469.2 ⟨ε, a, rfl⟩, by rw [aux_eq_lem_8453, aux_sym_1641, mul_comm ε, show v = (fun s => ϖ ^ ν s) * ε from funext b]⟩
theorem AuxStruct224.ex (h : g ∈ aux_sym_5566.G H Λ ⊤) : ∃ q, AuxStruct224 H Λ O.toSubring ϖ g q := aux_sym_10.aux_lem_28196 (P := fun g => ∃ q, AuxStruct224 H Λ O.toSubring ϖ g q)
  (fun u _ => (aux_eq_lem_5995 φ (aux_sym_10577 u)).imp fun _ ⟨t, a, e⟩ => ⟨1, one_mem _, t, a, by rw [e, one_mul]⟩)
  (fun _ a b _ _ => ⟨0, .U (aux_sym_10.aux_mem_lem_1901 a b trivial)⟩) (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩) h
theorem AuxStruct224.aux_sym_4629 (γ : AuxStruct77 H K) (h : g ∈ aux_sym_5566.G H Λ ⊤) (e : g * g' = 1) (k : AuxStruct224 H Λ O.toSubring ϖ b q) :
    AuxStruct224 H Λ O.toSubring ϖ (g' * b * g) q := by
  obtain ⟨a, f⟩ := AuxStruct224.ex φ h
  simpa using ((f.aux_decl_130 γ e).mul k).mul f
theorem aux_lem_15979 (σ : Std H) (h : ∀ i, (ϖ ^ (H.wt i ⬝ᵥ q)).1 ∈ O.toSubring) : q = 0 :=
  let ⟨a, b⟩ := box σ (B := 0) fun i => ((φ.pow _).1 (h i)).trans_eq (zero_add _).symm
  le_antisymm b a
variable (γ' : aux_sym_2617 H O.toSubring)
include γ'
theorem aux_eq_lem_2243 (h : g ∈ aux_sym_3053 H Λ ⊤) : ∃ q, ∃ s ∈ G H Λ O.toSubring, ∃ w, aux_sym_87 H w s ∧ g = H.aux_sym_9569 q ϖ * s := by
  have γ := γ'.map O.toSubring.subtype
  obtain ⟨a, w, b, ω, c, d⟩ := h
  obtain ⟨s, s1, w', s2, aux_sym_7098⟩ := aux_eq_lem_12810 γ'.x c
  obtain rfl : w' = w := AddEquiv.ext fun v => (aux_sym_7098 v).trans (d v).symm
  obtain ⟨t, t1, rfl⟩ := γ.d.aux_decl_310 γ.top.d.two a (aux_sym_5971 le_top s1) b s2
  obtain ⟨q, t, t2, rfl⟩ := aux_eq_lem_5995 φ t1
  obtain ⟨μ, e⟩ := aux_decl_343 w' q
  have m : aux_sym_87 H w' (s * t) := s2.mul (aux_lem_4425 t2)
  exact ⟨μ, _, mul_mem s1 (aux_sym_10.aux_lem_7219 t2), w', m, by rw [← mul_assoc, m.aux_sym_9569 e]⟩
theorem aux_mem_lem_2359 (h : AuxStruct224 H Λ O.toSubring ϖ g q) (h' : AuxStruct224 H Λ O.toSubring ϖ g q') : q - q' ∈ aux_sym_2857 H Λ := by
  have γ := (γ'.d.map O.toSubring.subtype).toAuxStruct77
  have σ := γ'.d.aux_sym_8325
  have r : aux_sym_7723 H Λ 1 := aux_sym_6287 σ
  obtain ⟨g', -, e⟩ := aux_lem_3476 γ h.aux_sym_208
  obtain ⟨u, a, t, b, f⟩ := h'.mul (h.aux_decl_130 γ e)
  obtain ⟨Z, mZ⟩ : ∃ Z : Set (aux_sym_5046 n K), ∀ z, z ∈ Z ↔ ∃ q ∈ aux_sym_2857 H Λ, ∃ k ∈ G H Λ O.toSubring, z = H.aux_sym_9569 q ϖ * k :=
    ⟨_, fun _ => Iff.rfl⟩
  have aux_sym_5944 : ∀ i j, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i + H.wt j = 0 → ∀ a, ∀ z ∈ Z, ∃ b, ∃ z' ∈ Z,
      x H i a * z = x H j b * z' := fun i j hi aux_sym_5336 e a z hz => by
    obtain ⟨q, hq, k, hk, rfl⟩ := (mZ z).1 hz
    rw [← mul_assoc, ← Units.mul_inv_cancel_left (ϖ ^ (H.wt i ⬝ᵥ q)) a, ← aux_eq_lem_6558]
    generalize (ϖ ^ (H.wt i ⬝ᵥ q))⁻¹.1 * a = a
    by_cases ha : a ∈ O
    · exact ⟨0, _, (mZ _).2 ⟨q, hq, _, mul_mem (aux_sym_10.aux_mem_lem_2281 hi aux_sym_5336 (show a ∈ O.toSubring from ha)) hk, rfl⟩, by
        rw [aux_eq_lem_213, one_mul, mul_assoc]⟩
    obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => ha (z ▸ zero_mem O)
    obtain ⟨m, ρ, b, c, k', aux_sym_5555, f⟩ := γ'.d.aux_sym_159 hi aux_sym_5336 e a ha
    obtain ⟨s, ε, p, rfl⟩ := φ.fac a
    refine ⟨(ϖ ^ (H.wt j ⬝ᵥ q)).1 * b, _, (mZ _).2 ⟨_, add_mem hq (zsmul_mem (AuxNs165.aux_decl_24 ⟨i, j, m, c, aux_sym_5336⟩) s), _,
      mul_mem (mul_mem (aux_sym_10.aux_lem_7219 (aux_mem_lem_1549 ρ p.1 p.2)) aux_sym_5555) hk, rfl⟩, ?_⟩
    rw [f, ← aux_lem_19528, aux_eq_lem_11501, ← aux_sym_611]
    simp only [← mul_assoc, aux_eq_lem_6558]
  obtain ⟨y, aux_sym_2778, z, hz, y2⟩ := aux_eq_lem_12331 γ σ aux_sym_5944 r a ((mZ t).2 ⟨0, zero_mem _, t, aux_sym_10.aux_lem_7219 b, by rw [aux_sym_5286, one_mul]⟩)
  obtain ⟨s, s1, k, aux_sym_5336, rfl⟩ := (mZ z).1 hz
  obtain ⟨k', aux_sym_5555, aux_sym_3657⟩ := aux_lem_3476 γ aux_sym_5336
  rw [e, ← mul_assoc, y2, ← mul_assoc] at f
  have f2 : H.aux_sym_9569 (q' + -q) ϖ * y * H.aux_sym_9569 s ϖ = k' := left_inv_eq_right_inv (by
    rw [mul_assoc (H.aux_sym_9569 _ ϖ), mul_assoc (H.aux_sym_9569 _ ϖ)]
    exact mul_eq_one_comm.1 f.symm) aux_sym_3657
  have := aux_lem_15979 φ σ (q := q' + -q + s) fun i => by
    have := aux_sym_10.aux_mem_lem_2079 γ'.d.two aux_sym_5555 i i
    rwa [← f2, aux_eq_lem_735, aux_eq_lem_5813 γ aux_sym_2778, one_mul, ← dotProduct_add] at this
  rwa [show q - q' = s by rw [eq_neg_of_add_eq_zero_right this]; abel]
omit φ γ'
theorem aux_lem_18527 (γ : aux_sym_2617 H K) {F : Type} [Field F] (ι : K →+* F) (h : g.map ι ∈ G H Λ ⊤) : g ∈ G H Λ ⊤ := by
  have δ := γ.map ι
  have r : aux_sym_7723 H Λ 1 := aux_sym_6287 γ.d.aux_sym_8325
  obtain ⟨u, a, s, ⟨s1, w, s2, ω, aux_sym_7098, aux_sym_9858⟩, u', c, e⟩ := δ.d.aux_sym_10505 r r h
  obtain ⟨μ, hμ⟩ := aux_decl_343 w.symm 1
  obtain ⟨y, aux_sym_2778, y2⟩ := aux_lem_13099 (P := fun u => ∃ y ∈ aux_sym_10408 H Λ ⊤ μ, u * s = s * y) ⟨1, one_mem _, by simp⟩ (fun i p q a _ => by
    obtain ⟨i', d, e1, -, e2, aux_sym_7858⟩ := s2.pass δ.d.toAuxStruct77 s1 p q.1
    exact ⟨_, aux_mem_lem_2095 e2 (by rw [e1, hμ]; exact q.2) trivial, aux_sym_7858 a⟩)
    (fun _ _ ⟨y, p, q⟩ ⟨y', p', q'⟩ => ⟨_, mul_mem p p', by rw [mul_assoc, q', ← mul_assoc, q, mul_assoc]⟩) a
  obtain ⟨v, v1, v', v2, rfl⟩ := aux_sym_10292 δ.d.toAuxStruct77 r aux_sym_2778
  obtain ⟨k, aux_sym_5336, w', aux_sym_5555, aux_sym_3657⟩ := γ.x.subring_eq_lem_2 aux_sym_7098
  obtain rfl : w' = w := AddEquiv.ext fun v => (LinearMap.congr_fun aux_sym_3657 v).trans (aux_sym_9858 v).symm
  obtain ⟨t, t1, rfl⟩ := δ.d.aux_decl_310 δ.top.d.two s1 (mem_of_ring_hom_subring_lem ι γ.d.two (fun _ _ => trivial) aux_sym_5336) s2
    fun i j f => (congrArg ι (aux_sym_5555 i j f)).trans ι.map_zero
  obtain ⟨k', aux_sym_9236, aux_sym_4183⟩ := aux_lem_3476 γ.d.toAuxStruct77 aux_sym_5336
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_eq_lem_13333 t1 v1
  rw [← one_mul g, ← aux_sym_4183, mul_assoc]
  refine mul_mem aux_sym_5336 ?_
  have f : (k' * g).map ι = z * t * (v' * u') := by
    rw [Matrix.map_mul, e, y2, ← aux_sym_619]
    simp only [← mul_assoc, ← Matrix.map_mul, mul_eq_one_comm.1 aux_sym_4183, Matrix.map_one _ ι.map_zero ι.map_one, one_mul]
  have f1 : (k' * g).map ι ∈ G H Λ ⊤ := f ▸ mul_mem (mul_mem (aux_sym_10.aux_lem_27901 aux_sym_7014) (aux_sym_10.aux_lem_7219 t1)) (aux_sym_10.aux_lem_27901 (mul_mem v2 c))
  generalize k' * g = g at f f1
  obtain ⟨g', g1, g2⟩ := aux_lem_3476 δ.d.toAuxStruct77 f1
  have u0 : g * g⁻¹ = 1 := mul_nonsing_inv _ (Ne.isUnit fun z => (isUnit_det_of_right_inverse g2).ne_zero
    ((ι.map_det g).symm.trans (by rw [z, map_zero])))
  obtain rfl : g' = g⁻¹.map ι := left_inv_eq_right_inv (mul_eq_one_comm.1 g2) (by
    rw [← Matrix.map_mul, u0, Matrix.map_one _ ι.map_zero ι.map_one])
  obtain ⟨d, rfl⟩ := aux_eq_lem_6182 t1
  obtain ⟨a, a1, a', a2, m, m1, rfl, aux_sym_1112⟩ := γ.x.aux_sym_7269 (ν := 1) (aux_lem_14785 ι ι.injective (aux_lem_5962 δ.d.toAuxStruct77 f1)) u0
    (fun i j k => (map_eq_zero ι).1 (aux_mem_lem_1235 f1 i j k)) (fun i j k => (map_eq_zero ι).1 (aux_mem_lem_1235 g1 i j k)) (Ne.isUnit fun z0 =>
      (δ.d.toAuxStruct77.aux_sym_8585 aux_sym_7014 (mul_mem v2 c) ((aux_sym_10.aux_lem_10361 t1).elim fun _ h => IsUnit.of_mul_eq_one _ h.2) fun i j k =>
        diagonal_apply_ne _ fun e => k (by rw [e])).ne_zero (by rw [← f]; exact (aux_lem_25841 ι g).symm.trans (by rw [z0, map_zero])))
  rw [Matrix.map_mul, Matrix.map_mul] at f
  have := (aux_lem_361 δ.d (mem_of_ring_hom_lem_22 ι γ.d.two a1) (aux_lem_17201 ι m1.2) (Matrix.ext fun i j => by
    rw [aux_sym_1158, mul_diagonal, mul_diagonal, diagonal_mul]
    split_ifs with p q
    · rw [one_mul]
    · rw [map_apply, aux_sym_1112 i j (by
        rw [p, zero_dotProduct, Int.sign_zero, Ne, Int.sign_eq_zero_iff_zero]
        exact aux_sym_6287 (Λ := ⊤) γ.d.aux_sym_8325 i q trivial), map_zero, mul_zero]
    all_goals rw [mul_zero, mul_zero]) (mem_of_ring_hom_lem_22 ι γ.d.two a2) aux_sym_7014 t1 (mul_mem v2 c) f).2.1
  exact mul_mem (mul_mem (aux_sym_10.aux_lem_27901 a1) (aux_sym_10.aux_lem_7219 (γ.d.tor m1.2 m1.1.exists_right_inv.choose_spec (fun i j k =>
    (map_eq_zero ι).1 ((aux_sym_6188 this i j).trans (aux_mem_lem_1043 (Set.mem_singleton _) d i j k))) fun _ => trivial))) (aux_sym_10.aux_lem_27901 a2)
theorem aux_sym_6495 : aux_sym_4504.auxDef_2625 := fun _ _ _ σ => σ.aux_sym_9587.imp fun c h => ⟨h.1, fun _ K _ _ _ ι ok _ =>
  aux_lem_18527 ⟨(h.2 c le_rfl K ok.unit').1, (h.2 c le_rfl K ok.unit').2⟩ ι⟩
end aux_sym_6671.aux_sym_5566.AuxNs3190
