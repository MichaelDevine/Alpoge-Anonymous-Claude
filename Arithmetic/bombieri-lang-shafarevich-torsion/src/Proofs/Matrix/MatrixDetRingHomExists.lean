import Proofs.NumberField.NumberFieldMvpolyMatrixDefs5
import Proofs.Convex.ConvexMatrixRingHomMem
import Proofs.Matrix.MatrixSubmoduleRingHomMem
import Proofs.MvPolynomial.MvpolyMatrixRingHom20
import Proofs.Matrix.MatrixFinrankLinearMap
import Proofs.Scheme.SchemeMatrixDetIff
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P.AuxNs1038
open Matrix
open aux_sym_2950.T (AuxNs420 AuxStruct67 aux_sym_3548 aux_sym_5356 aux_sym_106 aux_sym_5109)
open AuxNs2092.K (aux_sym_4990 V aux_sym_5201 sym)

theorem ring_hom_complex_exists_lem {g : ℕ} {ι : Type} [Fintype ι] {Λ : AddSubgroup (Fin g → ℂ)} {X : (Fin g → ℂ) → ι → ℂ} (h : aux_sym_5356 (RingHom.id ℂ) Λ X) :
    ∃ (n : ℕ) (f : (Fin g → ℂ) → Fin n → ℂ), aux_sym_5356 (RingHom.id ℂ) Λ f := by
  obtain ⟨h1, h2, h3⟩ := complex_deriv_iff_of_norm_lem (Fintype.equivFin ι).symm h.diff
  exact ⟨_, fun z => X z ∘ (Fintype.equivFin ι).symm, h1, fun z e => h.ne z ((h2 (X z) 0).1 e),
    fun z w => (exists_congr fun c => h2 (X z) (c • X w)).trans (h.inj z w),
    fun z t c e => h.aux_sym_8220 z t c ((h2 _ (c • X z)).1 ((h3 z t).symm.trans e)), h.aux_sym_1588,
    fun z _ _ _ => ⟨1, X z ∘ (Fintype.equivFin ι).symm, (one_smul ℂ (X z ∘ (Fintype.equivFin ι).symm)).symm⟩⟩

theorem tor (aux_sym_1707 : aux_sym_3085.complexDef_511) {g m : ℕ} {T : Type} [AddGroup T] (u : (Fin g → ℂ) →+ T) (k : AuxNs420 u.ker) (mem : T → Fin m → Prop) (val : T → Fin m → Fin m → ℂ)
    (h0 : ∀ P, ∃ j, mem P j) (h1 : ∀ P j, mem P j → val P j j = 1) (h2 : ∀ P j i, mem P j → val P j i ≠ 0 → mem P i)
    (h3 : ∀ P i j k, mem P i → mem P j → val P j k = val P j i * val P i k) (h4 : ∀ P Q j, mem P j → mem Q j → (∀ i, val P j i = val Q j i) → P = Q)
    (h5 : ∀ j i, IsOpen {z | mem (u z) j} ∧ DifferentiableOn ℂ (fun z => val (u z) j i) {z | mem (u z) j}) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (n : ℕ) (j : V (Fin g) →+ T) (Λ : AddSubgroup (Fin g → ℂ)) (H : Matrix (Fin g) (Fin g) ℂ) (ϑ : (Fin g → ℂ) → Fin m → ℂ),
      aux_sym_4990 Ω ∧ N.det ≠ 0 ∧ n ≠ 0 ∧ (∀ a, j a = u (N *ᵥ aux_sym_5201 Ω a)) ∧ j.ker ≤ aux_sym_5109 g ∧ (∀ l ∈ aux_sym_5109 g, j (n • l) = 0) ∧ (∀ z, z ∈ Λ ↔ u (N *ᵥ z) = 0) ∧ AuxNs420 Λ ∧
      (∃ (n : ℕ) (Λ' : AddSubgroup (Fin g → ℂ)) (f : (Fin g → ℂ) → Fin n → ℂ), Λ ≤ Λ' ∧ aux_sym_5356 (RingHom.id ℂ) Λ' f) ∧ aux_sym_3548 Λ H ϑ ∧
      (∀ a b, (aux_sym_106 H (aux_sym_5201 Ω a) (aux_sym_5201 Ω b)).im = sym a b) ∧ (∀ z, ϑ z ≠ 0) ∧ (∀ z w (κ : ℂ), ϑ z = κ • ϑ w → z - w ∈ Λ) ∧
      ∀ z i, mem (u (N *ᵥ z)) i → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • val (u (N *ᵥ z)) i := by
  have aux_sym_1771 : AuxStruct67 u.ker fun (W : Set (Fin g → ℂ)) (q : (Fin g → ℂ) → Fin m → ℂ) => ∃ j, W = {z | mem (u z) j} ∧ q = fun z => val (u z) j := by
    refine ⟨fun x => ?_, ?_, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := h0 (u x)
      exact ⟨{z | mem (u z) j}, fun z => val (u z) j, hj, j, rfl, rfl⟩
    · rintro _ _ ⟨j, rfl, rfl⟩
      exact ⟨(h5 j j).1, differentiableOn_pi.2 fun i => (h5 j i).2, aux_decl_774 (j := j) (h5 j j).1 fun z hz => h1 (u z) j hz⟩
    · rintro _ _ _ _ ⟨j, rfl, rfl⟩ ⟨j', rfl, rfl⟩
      exact ⟨fun z => val (u z) j' j, (h5 j' j).2.mono Set.inter_subset_right, fun z hz => funext fun i => h3 (u z) j j' i hz.1 hz.2⟩
    · rintro l hl _ _ ⟨j, rfl, rfl⟩
      have e : ∀ z, u (z + l) = u z := fun z => by rw [map_add, show u l = 0 from hl, add_zero]
      exact ⟨j, Set.ext fun z => iff_of_eq (congrArg (mem · j) (e z)), funext fun z => congrArg (val · j) (e z)⟩
  obtain ⟨H, ϑ, aux_sym_6746, aux_sym_4395⟩ := aux_sym_1771.aux_sym_153 k
  have t1 : ∀ z i, mem (u z) i → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • val (u z) i := fun z i p => aux_sym_4395 _ _ ⟨i, rfl, rfl⟩ z p
  have t2 : ∀ z, ϑ z ≠ 0 := fun z e => by
    obtain ⟨j, hj⟩ := h0 (u z)
    obtain ⟨κ, n, p⟩ := t1 z j hj
    have e1 : κ * val (u z) j j = 0 := congrFun (p.symm.trans e) j
    rw [h1 _ j hj, mul_one] at e1
    exact n e1
  have aux_sym_9222 : ∀ z w (κ : ℂ), ϑ z = κ • ϑ w → u z = u w := fun z w κ e => by
    obtain ⟨i, hi⟩ := h0 (u z)
    obtain ⟨j, hj⟩ := h0 (u w)
    obtain ⟨a, ha, p⟩ := t1 z i hi
    obtain ⟨b, -, q⟩ := t1 w j hj
    rw [p, q] at e
    exact aux_sym_187 mem val h1 h2 h3 h4 hi hj ha e
  obtain ⟨p1, p2, aux_sym_838⟩ := aux_sym_6746.aux_sym_233 k fun e => t2 0 (congrFun e 0)
  obtain ⟨Ω, N, n, sg, dt, n0, f1, f2, aux_sym_2616⟩ := aux_sym_1707 g u.ker H k (aux_decl_266 u.ker k.1 p1 fun v aux_sym_6589 =>
    (aux_sym_9222 v 0 1 (by rw [one_smul, ← aux_sym_838 v aux_sym_6589 0, zero_add])).trans (map_zero u)) p2
  obtain ⟨P, hP⟩ := sg.aux_lem_29120
  obtain ⟨j, Λ, hj, hΛ⟩ := hom u N P
  rw [hP] at hj
  obtain ⟨Λ', l1, aux_sym_1247⟩ := aux_sym_2950.T.ring_hom_complex_iff_lem_7 sg
  obtain ⟨n', f, aux_sym_2187⟩ := ring_hom_complex_exists_lem aux_sym_1247
  have e : ∀ z y, aux_sym_106 (Nᴴ * H * N) z y = aux_sym_106 H (N *ᵥ z) (N *ᵥ y) := aux_sym_7649 H N
  refine ⟨Ω, N, n, j, Λ, Nᴴ * H * N, fun z => ϑ (N *ᵥ z), sg, dt, n0, hj, fun a ha => f1 a ((hj a).symm.trans ha), fun l hl => (hj _).trans (f2 l hl), hΛ,
    aux_sym_5846 dt u.ker Λ hΛ k, ⟨n', Λ', f, fun z hz => ?_, aux_sym_2187⟩, ⟨isHermitian_conjTranspose_mul_mul N aux_sym_6746.aux_sym_8293, aux_sym_3635 N aux_sym_6746.diff, fun l hl => ?_⟩,
    fun a b => by rw [e, aux_sym_2616], fun z => t2 _, fun z w κ q => (hΛ _).2 ?_, fun z i => t1 _ i⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP] at hz ⊢
    exact (l1 a).2 (f1 a ((hΛ _).1 hz))
  · obtain ⟨χ, c1, c2⟩ := aux_sym_6746.aux_sym_5201 (N *ᵥ l) ((hΛ l).1 hl)
    refine ⟨χ, c1, fun z => ?_⟩
    rw [e, e]
    exact (congrArg ϑ (mulVec_add N z l)).trans (c2 _)
  · rw [mulVec_sub, map_sub, aux_sym_9222 _ _ κ q, sub_self]

end aux_sym_3085.P.AuxNs1038
