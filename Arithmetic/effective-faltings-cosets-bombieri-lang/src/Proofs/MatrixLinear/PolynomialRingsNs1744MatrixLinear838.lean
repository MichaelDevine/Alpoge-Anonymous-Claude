module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs1094

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1744
open MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : PolynomialRingsNs1094 ρ)

def matrixLinearDef_838 {A R : Type} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] (g : A →ₐ[k] R) (δ : A → R)
    (matrix_linear_le_lem_250 : ∀ a b, δ (a + b) = δ a + δ b) (hmul : ∀ a b, δ (a * b) = g a * δ b + g b * δ a)
    (hc : ∀ c : k, δ (algebraMap k A c) = 0) : A →ₐ[k] DualNumber R where
  toFun a := inl (g a) + inr (δ a)
  map_one' := by
    have := hc 1
    rw [map_one] at this
    ext <;> simp [this]
  map_mul' a b := by ext <;> simp [hmul] <;> ring
  map_zero' := by
    have h0 : δ 0 = 0 := by simpa using matrix_linear_le_lem_250 0 0
    ext <;> simp [h0]
  map_add' a b := by ext <;> simp [matrix_linear_le_lem_250]
  commutes' c := by ext <;> simp [hc, algebraMap_eq_inl']

theorem matrix_linear_eq_lem_9130 {A R : Type} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] (g : A →ₐ[k] R)
    (δ : A → R) (matrix_linear_le_lem_250 hmul hc) (a : A) : matrixLinearDef_838 g δ matrix_linear_le_lem_250 hmul hc a = inl (g a) + inr (δ a) := rfl

def matrixLinearDef_1566 {L : Type} [CommRing L] [Algebra k L] (D : Derivation k L L) : L →ₐ[k] DualNumber L :=
  matrixLinearDef_838 (AlgHom.id k L) D (fun a b => D.map_add a b)
    (fun a b => by simp [D.leibniz, smul_eq_mul]) (fun c => D.map_algebraMap c)

theorem matrix_linear_eq_lem_2950 {L : Type} [CommRing L] [Algebra k L] (D : Derivation k L L) (t : L) :
    matrixLinearDef_1566 D t = inl t + inr (D t) := rfl

theorem matrix_linear_eq_lem_7070 {R : Type} [CommRing R] [Algebra k R] {P : T.ArtinGaloisNs1088 R} {j} {x y : Fin (r + 1) → R}
    (hx : T.ArtinGaloisNs1958 P j x) (hy : T.ArtinGaloisNs1958 P j y) : x = y := by
  have h := T.prop_fld_2234 hx hy
  rwa [(T.matrix_linear_iff_lem_538 hx).1, one_smul] at h

theorem tensor_liouville_eq_lem_584 {R : Type} [CommRing R] [Algebra k R] {P : T.ArtinGaloisNs1088 R} {j} {x y : Fin (r + 1) → R}
    (hx : T.ArtinGaloisNs1958 P j x) (h : x = y) : T.ArtinGaloisNs1958 P j y := h ▸ hx

theorem matrix_linear_eq_lem_2198 {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.ArtinGaloisNs1958 (0 : T.ArtinGaloisNs1088 k) o e) (R : Type) [CommRing R]
    [Algebra k R] : T.ArtinGaloisNs1958 (0 : T.ArtinGaloisNs1088 R) o fun l => algebraMap k R (e l) := by
  have h := T.abelian_heights_iff_lem_144 (Algebra.ofId k R) h0
  rwa [map_zero] at h

theorem polynomial_rings_eq_lem_5064 {R : Type} [CommRing R] [Algebra k R] {P Q : T.ArtinGaloisNs1088 R} {j} {x y : Fin (r + 1) → R}
    (hx : T.ArtinGaloisNs1958 P j x) (hy : T.ArtinGaloisNs1958 Q j y) (h : x = y) : P = Q := T.ext hx (h ▸ hy)

theorem matrix_linear_eq_lem_5392 {R S U : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing U] [Algebra k U]
    (f : R →ₐ[k] S) (f' : S →ₐ[k] U) (g : R →ₐ[k] U) (h : ∀ u, f' (f u) = g u) (P : T.ArtinGaloisNs1088 R) :
    T.map f' (T.map f P) = T.map g P := by
  rw [T.map_map]; have : f'.comp f = g := AlgHom.ext h
  rw [this]

theorem matrix_linear_exists_of_surj_lem_6 {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (π : S →ₐ[k] R)
    (hπ : Function.Surjective π) (hnil : ∀ s, π s = 0 → IsNilpotent s) (P : T.ArtinGaloisNs1088 S) {j}
    (h : ∃ y, T.ArtinGaloisNs1958 (T.map π P) j y) : ∃ y, T.ArtinGaloisNs1958 P j y := by
  obtain ⟨I, hI⟩ := T.isOpen P j
  have h1 : I.map π = ⊤ := (hI R π).1 h
  obtain ⟨a, ha, polynomial_rings_lt_lem_106⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1 (h1 ▸ Submodule.mem_top : (1 : R) ∈ I.map π)
  have hn : IsNilpotent (a - 1) := hnil _ (by simp [polynomial_rings_lt_lem_106])
  have hu : IsUnit a := by simpa using hn.isUnit_one_add
  have hI' : I = ⊤ := Ideal.eq_top_of_isUnit_mem I ha hu
  obtain ⟨y, hy⟩ := (hI S (AlgHom.id k S)).2 (by simp [hI'])
  exact ⟨y, by rwa [T.map_id] at hy⟩

theorem matrix_linear_prop_lem_616 {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [IsCentralScalar R M] {s : TrivSqZeroExt R M} (h : s.fst = 0) : IsNilpotent s :=
  ⟨2, by ext <;> simp [pow_two, h]⟩

theorem matrix_linear_eq_of_mvpoly_poly_lem_552 {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (x : Fin (r + 1) → R) (p : MvPolynomial (Fin (r + 1)) k) : aeval (fun i => φ (x i)) p = φ (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

def ncard_abs_lt_of_card_lem (R : Type) [CommRing R] [Algebra k R] : DualNumber R →ₐ[k] DualNumber (DualNumber R) :=
  matrixLinearDef_838 ((inlAlgHom k R R).comp (fstHom k R R)) (fun u => inl u.snd) (fun a b => by simp)
    (fun a b => by ext <;> simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem matrix_linear_prop_lem_712 (R : Type) [CommRing R] [Algebra k R] (u : DualNumber R) :
    ncard_abs_lt_of_card_lem (k := k) R u = inl (inl u.fst) + inr (inl u.snd) := rfl

def swap (R : Type) [CommRing R] [Algebra k R] : DualNumber (DualNumber R) →ₐ[k] DualNumber (DualNumber R) :=
  matrixLinearDef_838 (matrixLinearDef_838 ((fstHom k R R).comp (fstHom k (DualNumber R) (DualNumber R))) (fun s => s.snd.fst)
      (fun a b => by simp) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl']))
    (fun s => inl s.fst.snd + inr s.snd.snd) (fun a b => by ext <;> simp <;> ring)
    (fun a b => by ext <;> simp [matrix_linear_eq_lem_9130] <;> ring) (fun c => by ext <;> simp [algebraMap_eq_inl'])

theorem matrix_linear_prop_lem_20 (R : Type) [CommRing R] [Algebra k R] (s : DualNumber (DualNumber R)) :
    swap (k := k) R s = inl (inl s.fst.fst + inr s.snd.fst) + inr (inl s.fst.snd + inr s.snd.snd) := rfl

def matrixLinearDef_642 (R : Type) [CommRing R] [Algebra k R] : DualNumber R →ₐ[k] DualNumber R :=
  matrixLinearDef_838 (fstHom k R R) (fun u => -u.snd) (fun a b => by simp; ring) (fun a b => by simp; ring)
    (fun c => by simp [algebraMap_eq_inl'])

theorem matrix_linear_prop_lem_272 (R : Type) [CommRing R] [Algebra k R] (u : DualNumber R) :
    matrixLinearDef_642 (k := k) R u = inl u.fst + inr (-u.snd) := rfl

theorem matrix_linear_eq_lem_14024 {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.ArtinGaloisNs1958 (0 : T.ArtinGaloisNs1088 k) o e) (ht : T.PolynomialRingsStruct366 o e)
    {R : Type} [CommRing R] [Algebra k R] {m m' : Fin (r + 1) → R} {P Q : T.ArtinGaloisNs1088 (DualNumber R)}
    (hP : T.ArtinGaloisNs1958 P o fun a => inl (algebraMap k R (e a)) + inr (m a))
    (hQ : T.ArtinGaloisNs1958 Q o fun a => inl (algebraMap k R (e a)) + inr (m' a)) :
    T.ArtinGaloisNs1958 (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (m a - m' a) := by
  have hN : T.ArtinGaloisNs1958 (T.map (matrixLinearDef_642 R) Q) o fun a => inl (algebraMap k R (e a)) + inr (-m' a) :=
    tensor_liouville_eq_lem_584 T (T.abelian_heights_iff_lem_144 _ hQ) (by funext a; simp [matrix_linear_prop_lem_272])
  have hz : Q + T.map (matrixLinearDef_642 R) Q = 0 :=
    polynomial_rings_eq_lem_5064 T (ht R m' (fun a => -m' a) Q _ hQ hN) (matrix_linear_eq_lem_2198 T h0 _) (by funext a; ext <;> simp [algebraMap_eq_inl'])
  have h := ht R m (fun a => -m' a) P _ hP hN
  rw [← neg_eq_of_add_eq_zero_right hz, ← sub_eq_add_neg] at h
  exact tensor_liouville_eq_lem_584 T h (by funext a; simp [sub_eq_add_neg])

theorem matrix_linear_prop_lem_592 {R : Type} [CommRing R] [Algebra k R] {P : T.ArtinGaloisNs1088 R} {j} {x : Fin (r + 1) → R}
    (hP : T.ArtinGaloisNs1958 P j x) (hj : ¬T.IsChart j) (Q : T.ArtinGaloisNs1088 R) (i) (y : Fin (r + 1) → R) : T.ArtinGaloisNs1958 Q i y := by
  have : Subsingleton R := not_nontrivial_iff_subsingleton.mp fun h => hj (T.schemes_curves_mem_lem_198 hP)
  obtain ⟨I, hI⟩ := T.isOpen Q i
  obtain ⟨z, hz⟩ := (hI R (AlgHom.id k R)).2 (Subsingleton.elim _ _)
  rw [T.map_id] at hz
  exact tensor_liouville_eq_lem_584 T hz (Subsingleton.elim _ _)

end Corollaries.LogCotangent.PolynomialRingsNs1744
