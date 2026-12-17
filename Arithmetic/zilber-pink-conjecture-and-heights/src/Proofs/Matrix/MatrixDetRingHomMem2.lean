import Proofs.Ideal.IdealLocalRingLocalization4
import Proofs.Matrix.MatrixLinearMapLocalRingMem6
import Proofs.Matrix.MatrixIdealLocalRingDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5168
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_5566
open aux_sym_7836 (AuxNs4060)
open Lie (AuxNs120)
open aux_sym_10 (AuxNs1249 aux_sym_10328 aux_sym_2003)
variable {n l k : ℕ} {H : AuxNs4060 n l} {R O : Type} [CommRing R] [CommRing O] {Λ : AuxStruct24 l} {ρ μ : Fin l → ℤ} {S : Set (Fin l → ℤ)}
  {g g' u w : aux_sym_5046 n R} {y y' : aux_sym_3583 n R} {M : aux_sym_5046 n O} {f : O →+* R}
theorem aux_decl_254 : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
theorem aux_sym_3 (aux_sym_4494 : Function.Injective f) : Function.Injective (f.mapMatrix : aux_sym_5046 n O → aux_sym_5046 n R) := fun _ _ h => Matrix.map_injective aux_sym_4494 h
theorem aux_lem_13832 (f : O →+* R) (h : M ∈ AuxStruct242 H O S) : f.mapMatrix M ∈ AuxStruct242 H R S := fun i j e => by
  rw [RingHom.mapMatrix_apply, map_apply, h i j e, map_zero]
theorem aux_mem_lem_672 (aux_sym_4494 : Function.Injective f) (h : f.mapMatrix M ∈ AuxStruct242 H R S) : M ∈ AuxStruct242 H O S := fun i j e =>
  aux_sym_4494 ((h i j e).trans f.map_zero.symm)
theorem eq_of_ring_hom_lem_405 (f : O →+* R) (y : aux_sym_3583 n O) : f.mapMatrix (ad H.L O y) = ad H.L R (f ∘ y) := by
  ext; simp [ad, Matrix.sum_apply]
theorem aux_lem_23554 (aux_sym_4494 : Function.Injective f) (h : aux_sym_10576 H.L (f.mapMatrix M)) : aux_sym_10576 H.L M :=
  aux_lem_1673 fun i => sub_eq_zero.1 (aux_sym_3 aux_sym_4494 (by rw [of_ring_hom_lem_21, h, sub_self, map_zero]))
theorem aux_sym_2164 (a : AuxNs120 H.L g) (b : AuxNs120 H.L g') : AuxNs120 H.L (g * g') := ⟨a.1.mul b.1, aux_sym_10576.mul a.2 b.2⟩
theorem aux_lem_16091 (f : O →+* R) (a : AuxNs120 H.L M) : AuxNs120 H.L (f.mapMatrix M) := ⟨a.1.map _, of_ring_hom_lem_175 f a.2⟩
theorem aux_lem_273 (a : AuxNs120 H.L g) : ∃ g', AuxNs120 H.L g' ∧ g * g' = 1 ∧ g' * g = 1 :=
  let ⟨u, e⟩ := a.1; ⟨u⁻¹.1, ⟨u⁻¹.isUnit, aux_sym_10576.aux_decl_130 a.2 (e ▸ u.mul_inv)⟩, e ▸ u.mul_inv, e ▸ u.inv_mul⟩
theorem aux_eq_lem_4324 (h : g ∈ AuxStruct242 H R (aux_sym_1389 Λ μ)) (d : ℤ → R) : (g * diagonal fun i => d (H.wt i ⬝ᵥ μ)) = (diagonal fun i => d (H.wt i ⬝ᵥ μ)) * g := by
  ext a b
  rw [mul_diagonal, diagonal_mul, mul_comm]
  by_cases c : H.wt a - H.wt b ∈ aux_sym_1389 Λ μ
  · rw [show H.wt a ⬝ᵥ μ = H.wt b ⬝ᵥ μ from sub_eq_zero.1 ((sub_dotProduct _ _ μ).symm.trans (aux_sym_10.aux_iff_lem_1787.1 c).2)]
  · rw [h a b c, mul_zero, mul_zero]

variable (H Λ ρ k) in
def aux_sym_5268 (g : aux_sym_5046 n R) (y : aux_sym_3583 n R) : Prop := ad H.L R y ∈ AuxStruct242 H R (aux_sym_326 Λ ρ k) ∧ g - 1 - ad H.L R y ∈ AuxStruct242 H R (aux_sym_326 Λ ρ (k + 1))
theorem aux_sym_5268.aux_sym_60 (h : aux_sym_5268 k H Λ ρ g y) : g - 1 ∈ AuxStruct242 H R (aux_sym_326 Λ ρ k) := by simpa using add_mem (aux_sym_5843 h.2 k.le_succ) h.1
theorem aux_sym_5268.mul (h : aux_sym_5268 k H Λ ρ g y) (h' : aux_sym_5268 k H Λ ρ g' y') : aux_sym_5268 k H Λ ρ (g * g') (y + y') :=
  ⟨by rw [aux_sym_5935]; exact add_mem h.1 h'.1, by
    rw [aux_sym_5935, show g * g' - 1 - (ad H.L R y + ad H.L R y') = g - 1 - ad H.L R y + (g' - 1 - ad H.L R y') + (g - 1) * (g' - 1) by noncomm_ring]
    exact add_mem (add_mem h.2 h'.2) (aux_sym_5843 (aux_lem_5778 aux_decl_254 h.aux_sym_60 h'.aux_sym_60) (by omega))⟩
theorem aux_sym_5268.map {y : aux_sym_3583 n O} (h : aux_sym_5268 k H Λ ρ M y) (f : O →+* R) : aux_sym_5268 k H Λ ρ (f.mapMatrix M) (f ∘ y) :=
  ⟨eq_of_ring_hom_lem_405 f y ▸ aux_lem_13832 f h.1, by have := aux_lem_13832 f h.2; rwa [map_sub, map_sub, map_one, eq_of_ring_hom_lem_405] at this⟩
theorem aux_sym_5268.ex (γ : AuxStruct77 H R) (h : aux_sym_10576 H.L g) (e : g - 1 ∈ AuxStruct242 H R (aux_sym_326 Λ ρ k)) : ∃ y, aux_sym_5268 k H Λ ρ g y := aux_mem_lem_1545 γ (by simpa using h) e
theorem aux_sym_5268.aux_sym_1952 (γ : AuxStruct77 H R) (h : aux_sym_5268 k H Λ ρ g y) (h' : aux_sym_5268 k H Λ ρ g y') {i} (hi : H.wt i ∉ aux_sym_326 Λ ρ (k + 1)) : y i = y' i :=
  sub_eq_zero.1 (γ.aux_decl_429 (y := y - y') (by have := sub_mem h'.2 h.2; rwa [sub_sub_sub_cancel_left, ← aux_sym_6328] at this) hi)
theorem aux_sym_5268.exp (γ : AuxStruct77 H R) (hy : ∀ i, H.wt i ∉ aux_sym_326 Λ ρ k → y i = 0) : ∃ u ∈ aux_sym_10408 H Λ ⊤ ρ, aux_sym_5268 k H Λ ρ u y :=
  let ⟨u, a, b⟩ := γ.aux_sym_4048 hy; ⟨u, a, aux_sym_3170 hy, b⟩

variable (H f) in
def aux_sym_10424 : Submonoid (aux_sym_5046 n R) where
  carrier := {g | ∃ M, AuxNs120 H.L M ∧ f.mapMatrix M = g}
  one_mem' := ⟨1, ⟨isUnit_one, aux_lem_25729⟩, map_one _⟩
  mul_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, aux_sym_2164 ha hb, map_mul _ _ _⟩
theorem aux_eq_lem_11746 (h : g ∈ aux_sym_10424 H f) : ∃ g' ∈ aux_sym_10424 H f, g * g' = 1 ∧ g' * g = 1 := by
  obtain ⟨M, a, rfl⟩ := h
  obtain ⟨M', b, c, d⟩ := aux_lem_273 a
  exact ⟨_, ⟨M', b, rfl⟩, by rw [← map_mul, c, map_one], by rw [← map_mul, d, map_one]⟩
theorem aux_mem_lem_1313 (h : g * g' ∈ aux_sym_10424 H f) (h' : g' ∈ aux_sym_10424 H f) : g ∈ aux_sym_10424 H f := by
  obtain ⟨a, b, c, -⟩ := aux_eq_lem_11746 h'
  have := mul_mem h b
  rwa [mul_assoc, c, mul_one] at this
theorem aux_mem_lem_1437 (γ : AuxStruct77 H O) (aux_sym_4494 : Function.Injective f) (h : AuxNs120 H.L g) (e : ∀ a b, ∃ y, f y = g a b) : g ∈ aux_sym_10424 H f := by
  choose M hM using e
  obtain rfl : f.mapMatrix (of M) = g := Matrix.ext hM
  obtain ⟨g', -, c, -⟩ := aux_lem_273 h
  have := congrArg det (aux_sym_10576.aux_sym_9261 h.2 c)
  rw [det_mul, det_mul, det_transpose, ← RingHom.map_det, det_eq_lem_81, ← map_intCast f, ← det_eq_lem_81, ← map_mul, ← map_mul] at this
  exact ⟨_, ⟨(isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right ((aux_sym_4494 this).symm ▸ γ.aux_sym_9261)), aux_lem_23554 aux_sym_4494 h.2⟩, rfl⟩

section
variable {φ : O →+* O} {ψ : R →+* R} {c : ℚ →+* R} (hψ : ∀ a, ψ (f a) = f (φ a))
include hψ
theorem aux_mem_lem_331 (h : g ∈ aux_sym_10424 H f) : ψ.mapMatrix g ∈ aux_sym_10424 H f := by
  obtain ⟨M, a, rfl⟩ := h
  exact ⟨_, aux_lem_16091 φ a, Matrix.ext fun _ _ => (hψ _).symm⟩
omit hψ in
theorem aux_eq_lem_10823 (g : aux_sym_5046 n ℚ) : ψ.mapMatrix (c.mapMatrix g) = c.mapMatrix g :=
  Matrix.ext fun _ _ => congrFun (congrArg DFunLike.coe (Subsingleton.elim (ψ.comp c) c)) _
variable (γ : AuxNs1249 H O) (γ₀ : AuxStruct77 H ℚ) (aux_sym_4494 : Function.Injective f) (as : ∀ a b, ψ a - a = f b → ∃ q b, a = f b + c q)
include γ γ₀ aux_sym_4494 as
omit hψ in
theorem aux_sym_302 (hu : u ∈ aux_sym_10408 H Λ ⊤ ρ) (hw : w ∈ aux_sym_10424 H f) (e : ψ.mapMatrix u = w * u) (hk : u - 1 ∈ AuxStruct242 H R (aux_sym_326 Λ ρ k)) :
    ∃ v ∈ aux_sym_10408 H Λ ⊤ ρ, ∃ u₀ ∈ aux_sym_10408 H Λ ⊤ ρ, f.mapMatrix v * u * c.mapMatrix u₀ - 1 ∈ AuxStruct242 H R (aux_sym_326 Λ ρ (k + 1)) := by
  have δ := (γ.map f).toAuxStruct77
  obtain ⟨y, hy⟩ := aux_sym_5268.ex δ (δ.aux_sym_2245.1 hu).1 hk
  obtain ⟨u', hu', e1, -⟩ := δ.aux_lem_11867 hu
  obtain ⟨W, hW, rfl⟩ := hw
  have d := sub_mem (hy.map ψ).aux_sym_60 hk
  have aux_sym_3055 := add_mem d (aux_sym_5843 (aux_lem_5778 aux_decl_254 d (δ.aux_sym_2245.1 hu').2) (by omega : k ≤ _))
  rw [e, mul_sub, mul_one, add_sub_cancel, sub_sub_sub_cancel_right, sub_mul, mul_assoc, e1, mul_one] at aux_sym_3055
  obtain ⟨y', hy'⟩ := aux_sym_5268.ex γ.toAuxStruct77 hW.2 (aux_mem_lem_672 aux_sym_4494 (by rw [map_sub, map_one]; exact aux_sym_3055))
  have : ∀ i, ∃ q b, (H.wt i ∉ aux_sym_326 Λ ρ k → q = 0 ∧ b = 0) ∧ (H.wt i ∉ aux_sym_326 Λ ρ (k + 1) → y i = f b + c q) := fun i => by
    by_cases h : H.wt i ∈ aux_sym_326 Λ ρ k ∧ H.wt i ∉ aux_sym_326 Λ ρ (k + 1)
    · have z := (hy'.map f).mul hy
      rw [← e] at z
      have z := aux_sym_5268.aux_sym_1952 δ (hy.map ψ) z h.2
      obtain ⟨q, b, a⟩ := as (y i) (y' i) (sub_eq_of_eq_add z)
      exact ⟨q, b, fun a => absurd h.1 a, fun _ => a⟩
    · exact ⟨0, 0, fun _ => ⟨rfl, rfl⟩, fun a => by rw [δ.aux_decl_429 hy.1 fun b => h ⟨b, a⟩, map_zero, map_zero, add_zero]⟩
  choose q b h0 h1 using this
  obtain ⟨v, aux_sym_6589, l1⟩ := aux_sym_5268.exp γ.toAuxStruct77 (y := -b) fun i a => neg_eq_zero.2 (h0 i a).2
  obtain ⟨u₀, h_step_22970, aux_sym_1247⟩ := aux_sym_5268.exp γ₀ (y := -q) fun i a => neg_eq_zero.2 (h0 i a).1
  have := add_mem (((l1.map f).mul hy).mul (aux_sym_1247.map c)).2 (aux_sym_3170 (y := f ∘ (-b) + y + c ∘ (-q)) fun i a => by simp [h1 i a])
  exact ⟨v, aux_sym_6589, u₀, h_step_22970, by rwa [sub_add_cancel] at this⟩
theorem peel (hu : u ∈ aux_sym_10408 H Λ ⊤ ρ) (hw : w ∈ aux_sym_10424 H f) (e : ψ.mapMatrix u = w * u) :
    ∃ u₀ ∈ aux_sym_10408 H Λ ⊤ ρ, u * c.mapMatrix u₀ ∈ aux_sym_10424 H f := by
  have ia : ∀ v ∈ aux_sym_10408 H Λ (⊤ : Subring O) ρ, f.mapMatrix v ∈ aux_sym_10424 H f := fun v a => ⟨v, γ.toAuxStruct77.aux_lem_22736 (aux_lem_27901 a), rfl⟩
  have : ∀ k, ∃ v ∈ aux_sym_10408 H Λ ⊤ ρ, ∃ u₀ ∈ aux_sym_10408 H Λ ⊤ ρ, f.mapMatrix v * u * c.mapMatrix u₀ - 1 ∈ AuxStruct242 H R (aux_sym_326 Λ ρ k) := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, 1, one_mem _, by rw [map_one, map_one, one_mul, mul_one]; exact ((γ.map f).aux_sym_2245.1 hu).2⟩
    | succ k ih =>
      obtain ⟨v, aux_sym_6589, u₀, h₀, h⟩ := ih
      obtain ⟨v', a, -, b⟩ := aux_eq_lem_11746 (ia v aux_sym_6589)
      obtain ⟨v₁, hv₁, u₁, h₁, h⟩ := aux_sym_302 γ γ₀ aux_sym_4494 as (mul_mem (mul_mem (aux_mem_lem_2209 f γ.two aux_sym_6589) hu) (aux_mem_lem_2209 c γ₀.two h₀))
        (mul_mem (mul_mem (aux_mem_lem_331 hψ (ia v aux_sym_6589)) hw) a) (by
          rw [map_mul, map_mul, aux_eq_lem_10823, e]; simp only [mul_assoc]; rw [← mul_assoc v', b, one_mul]) h
      exact ⟨_, mul_mem hv₁ aux_sym_6589, _, mul_mem h₀ h₁, by simpa only [map_mul, mul_assoc] using h⟩
  obtain ⟨B, hB⟩ := Finite.exists_le fun x : Fin n × Fin n => ((H.wt x.1 - H.wt x.2) ⬝ᵥ ρ).toNat
  obtain ⟨v, aux_sym_6589, u₀, h₀, h⟩ := this B
  obtain ⟨v', a, -, b⟩ := aux_eq_lem_11746 (ia v aux_sym_6589)
  have z : f.mapMatrix v * u * c.mapMatrix u₀ = 1 := sub_eq_zero.1 (Matrix.ext fun i j => h i j fun a => by
    have := a.2; have := hB (i, j); dsimp only at this; omega)
  exact ⟨u₀, h₀, by rwa [← one_mul (u * _), ← b, mul_assoc, ← mul_assoc _ u, z, mul_one]⟩
end

theorem aux_decl_209 {F : Type} [Field F] {f : O →+* F} {φ : O →+* O} {ψ : F →+* F} {c : ℚ →+* F} (hψ : ∀ a, ψ (f a) = f (φ a))
    (γ : AuxNs1249 H O) (γ₀ : AuxStruct77 H ℚ) (aux_sym_4494 : Function.Injective f) (as : ∀ a b, ψ a - a = f b → ∃ q b, a = f b + c q)
    {V : ValuationSubring F} (hV : ∀ a, a ∈ V ↔ ∃ b, f b = a) {ϖ : ℚˣ}
    (aux_sym_3081 : ∀ a : Fˣ, ∃ (r : ℤ) (u : Oˣ), a = Units.map c ϖ ^ r * Units.map f.toMonoidHom u) {g w k : aux_sym_5046 n F} (hg : AuxNs120 H.L g)
    (hk : k ∈ G H ⊤ ⊤) (e1 : g = f.mapMatrix M * k) (hs : g ∈ AuxStruct242 H F (aux_sym_1389 ⊤ μ)) (hw : w ∈ aux_sym_10424 H f) (e : ψ.mapMatrix g = w * g) :
    ∃ m ∈ G H (aux_sym_1389 ⊤ μ) ⊤, g * c.mapMatrix m ∈ aux_sym_10424 H f := by
  have δ := (γ.map f).toAuxStruct77
  have h_step_23633 : AuxNs1249 H V.toSubring := γ.map (f.codRestrict V.toSubring fun a => (hV _).2 ⟨a, rfl⟩)
  have aux_sym_1358 : ∀ {Λ g}, g ∈ G H Λ V.toSubring → g ∈ aux_sym_10424 H f := fun h => aux_mem_lem_1437 γ.toAuxStruct77 aux_sym_4494 (δ.aux_lem_22736 h) fun a b => (hV _).1 (aux_mem_lem_2079 h_step_23633.two h a b)
  obtain ⟨ρ, aux_sym_6612, r1, -⟩ := γ.aux_sym_8325.refine μ
  obtain ⟨k', hk', aux_sym_2730, -⟩ := δ.aux_lem_3476 hk
  obtain ⟨u, hu, t, ht, k₀, hk₀, rfl⟩ := h_step_23633.aux_sym_5282 (μ := ρ) (fun i a _ => aux_sym_6612 i a) hk'
  have z : ∀ v ∈ aux_sym_1389 ⊤ μ, v ∈ (⊤ : AuxStruct24 l) ∧ v ⬝ᵥ μ = 0 := fun v => aux_sym_10.aux_iff_lem_1787.1
  obtain ⟨m, hm, N, hN, e2⟩ := δ.aux_eq_lem_5765 z (mul_mem (δ.aux_le_lem_4764 z (fun v a b => aux_sym_10.aux_iff_lem_1787.2 ⟨a, b⟩) r1 hu) (δ.aux_mem_lem_222 z (aux_lem_7219 ht)))
  obtain ⟨_, ⟨K, -, rfl⟩, aux_sym_5336, -⟩ := aux_eq_lem_11746 (aux_sym_1358 hk₀)
  have aux_sym_7858 : g * m * N = f.mapMatrix (M * K) := by
    rw [map_mul, mul_assoc, ← e2, e1, mul_assoc, ← mul_one (u * t), ← aux_sym_5336, ← mul_assoc (u * t), ← mul_assoc k, aux_sym_2730, one_mul]
  have aux_sym_7426 := aux_mem_lem_1909 hs (aux_sym_10.aux_mem_lem_1235 hm) aux_decl_254
  have aux_sym_7635 : g * m ∈ aux_sym_10424 H f := aux_mem_lem_1437 γ.toAuxStruct77 aux_sym_4494 (aux_sym_2164 hg (δ.aux_lem_22736 hm)) fun a b => by
    by_cases h : H.wt a - H.wt b ∈ aux_sym_1389 ⊤ μ
    · have := aux_mem_lem_1909 (S'' := {v | 0 < v ⬝ᵥ μ}) aux_sym_7426 (δ.aux_sym_2245.1 hN).2
        (fun v x w y => by rw [Set.mem_setOf_eq, add_dotProduct, (z v x).2, zero_add]; exact y.2) a b (z _ h).2.not_gt
      rw [mul_sub, mul_one, aux_sym_7858, Matrix.sub_apply, sub_eq_zero] at this
      exact ⟨_, this⟩
    · exact ⟨0, by rw [map_zero, aux_sym_7426 a b h]⟩
  obtain ⟨u, hu, t, ht, k₁, hk₁, rfl⟩ := h_step_23633.aux_sym_5282 (μ := ρ) (fun i a _ => aux_sym_6612 i a) hm
  obtain ⟨τ, -, rfl⟩ := aux_sym_10.aux_sym_5469.1 ht
  choose r ε hτ using fun k => aux_sym_3081 (τ k)
  have aux_sym_4369 : aux_sym_2003 H τ = H.aux_sym_9569 r (Units.map c ϖ) * aux_sym_2003 H fun k => Units.map f.toMonoidHom (ε k) := by
    rw [aux_sym_10.aux_eq_lem_8453, aux_sym_10.aux_sym_1641]; exact congrArg _ (funext hτ)
  obtain ⟨y, hy, aux_sym_755⟩ := aux_sym_10.aux_eq_lem_13333 (aux_sym_10.subring_mem_lem_12 (-r) (Units.map c ϖ)) hu
  have aux_sym_6595 : u * H.aux_sym_9569 r (Units.map c ϖ) = H.aux_sym_9569 r (Units.map c ϖ) * y := by
    rw [← one_mul u, ← aux_sym_10.aux_eq_lem_1721 (H := H) r (Units.map c ϖ), mul_assoc _ _ u, aux_sym_755, mul_assoc, mul_assoc,
      mul_eq_one_comm.1 (aux_sym_10.aux_eq_lem_1721 (H := H) (R := F) r (Units.map (c : ℚ →* F) ϖ)), mul_one]
  rw [aux_sym_4369, ← mul_assoc, ← mul_assoc u, aux_sym_6595, ← mul_assoc, ← mul_assoc, ← aux_sym_10593] at aux_sym_7635
  have aux_sym_4725 := aux_mem_lem_1313 (aux_mem_lem_1313 aux_sym_7635 (aux_sym_1358 hk₁)) (aux_sym_1358 (Λ := ⊤) (aux_lem_7219 (aux_sym_10.aux_sym_5469.2
    ⟨_, fun k => ⟨(hV _).2 ⟨_, rfl⟩, (hV _).2 ⟨(ε k)⁻¹.1, rfl⟩⟩, rfl⟩)))
  obtain ⟨y', hy', aux_sym_2778, -⟩ := δ.aux_lem_11867 hy
  obtain ⟨a, ha, -, a1⟩ := aux_eq_lem_11746 (aux_mem_lem_331 hψ aux_sym_4725)
  obtain ⟨u₀, h₀, aux_sym_5959⟩ := peel hψ γ γ₀ aux_sym_4494 as hy' (mul_mem (mul_mem ha hw) aux_sym_4725) (by
    rw [← one_mul (ψ.mapMatrix y'), ← a1, mul_assoc, ← map_mul, mul_assoc _ y, aux_sym_2778, mul_one, map_mul, aux_eq_lem_10823, e]
    simp only [mul_assoc, aux_sym_2778, mul_one])
  have := mul_mem aux_sym_4725 aux_sym_5959
  rw [← mul_assoc, mul_assoc _ y, aux_sym_2778, mul_one, mul_assoc, ← map_mul] at this
  exact ⟨_, mul_mem (aux_lem_7219 (aux_sym_10.subring_mem_lem_12 r ϖ)) (aux_lem_27901 h₀), this⟩

end aux_sym_6671.AuxNs5168
