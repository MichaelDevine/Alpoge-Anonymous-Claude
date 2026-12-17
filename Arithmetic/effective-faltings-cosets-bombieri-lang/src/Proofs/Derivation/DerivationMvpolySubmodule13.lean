module
public import Proofs.Derivation.DerivationMvpolyIdealDefs

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5208
open MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : AuxNs3260 ρ)

def algHomDef_150 {A R : Type} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] (g : A →ₐ[k] R) (δ : A → R)
    (aux_sym_1264 : ∀ a b, δ (a + b) = δ a + δ b) (hmul : ∀ a b, δ (a * b) = g a * δ b + g b * δ a)
    (hc : ∀ c : k, δ (algebraMap k A c) = 0) : A →ₐ[k] DualNumber R where
  toFun a := inl (g a) + inr (δ a)
  map_one' := by
    have := hc 1
    rw [map_one] at this
    ext <;> simp [this]
  map_mul' a b := by ext <;> simp [hmul] <;> ring
  map_zero' := by
    have h0 : δ 0 = 0 := by simpa using aux_sym_1264 0 0
    ext <;> simp [h0]
  map_add' a b := by ext <;> simp [aux_sym_1264]
  commutes' c := by ext <;> simp [hc, algebraMap_eq_inl']

theorem eq_of_alg_hom_lem_192 {A R : Type} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] (g : A →ₐ[k] R)
    (δ : A → R) (aux_sym_1264 hmul hc) (a : A) : algHomDef_150 g δ aux_sym_1264 hmul hc a = inl (g a) + inr (δ a) := rfl

def derivationAlgHomDef_34 {L : Type} [CommRing L] [Algebra k L] (D : Derivation k L L) : L →ₐ[k] DualNumber L :=
  algHomDef_150 (AlgHom.id k L) D (fun a b => D.map_add a b)
    (fun a b => by simp [D.leibniz, smul_eq_mul]) (fun c => D.map_algebraMap c)

theorem eq_of_derivation_lem_151 {L : Type} [CommRing L] [Algebra k L] (D : Derivation k L L) (t : L) :
    derivationAlgHomDef_34 D t = inl t + inr (D t) := rfl

theorem aux_eq_lem_8230 {R : Type} [CommRing R] [Algebra k R] {P : T.aux_sym_3628 R} {j} {x y : Fin (r + 1) → R}
    (hx : T.aux_sym_6738 P j x) (hy : T.aux_sym_6738 P j y) : x = y := by
  have h := T.fld_2793 hx hy
  rwa [(T.aux_sym_4737 hx).1, one_smul] at h

theorem aux_lem_19846 {R : Type} [CommRing R] [Algebra k R] {P : T.aux_sym_3628 R} {j} {x y : Fin (r + 1) → R}
    (hx : T.aux_sym_6738 P j x) (h : x = y) : T.aux_sym_6738 P j y := h ▸ hx

theorem alg_hom_lem_40 {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.aux_sym_6738 (0 : T.aux_sym_3628 k) o e) (R : Type) [CommRing R]
    [Algebra k R] : T.aux_sym_6738 (0 : T.aux_sym_3628 R) o fun l => algebraMap k R (e l) := by
  have h := T.aux_sym_8828 (Algebra.ofId k R) h0
  rwa [map_zero] at h

theorem aux_eq_lem_11290 {R : Type} [CommRing R] [Algebra k R] {P Q : T.aux_sym_3628 R} {j} {x y : Fin (r + 1) → R}
    (hx : T.aux_sym_6738 P j x) (hy : T.aux_sym_6738 Q j y) (h : x = y) : P = Q := T.ext hx (h ▸ hy)

theorem eq_of_alg_hom_lem_116 {R S U : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing U] [Algebra k U]
    (f : R →ₐ[k] S) (f' : S →ₐ[k] U) (g : R →ₐ[k] U) (h : ∀ u, f' (f u) = g u) (P : T.aux_sym_3628 R) :
    T.map f' (T.map f P) = T.map g P := by
  rw [T.map_map]; have : f'.comp f = g := AlgHom.ext h
  rw [this]

theorem exists_of_alg_hom_lem_10 {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (π : S →ₐ[k] R)
    (hπ : Function.Surjective π) (hnil : ∀ s, π s = 0 → IsNilpotent s) (P : T.aux_sym_3628 S) {j}
    (h : ∃ y, T.aux_sym_6738 (T.map π P) j y) : ∃ y, T.aux_sym_6738 P j y := by
  obtain ⟨I, hI⟩ := T.isOpen P j
  have h1 : I.map π = ⊤ := (hI R π).1 h
  obtain ⟨a, ha, aux_sym_4153⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1 (h1 ▸ Submodule.mem_top : (1 : R) ∈ I.map π)
  have hn : IsNilpotent (a - 1) := hnil _ (by simp [aux_sym_4153])
  have hu : IsUnit a := by simpa using hn.isUnit_one_add
  have hI' : I = ⊤ := Ideal.eq_top_of_isUnit_mem I ha hu
  obtain ⟨y, hy⟩ := (hI S (AlgHom.id k S)).2 (by simp [hI'])
  exact ⟨y, by rwa [T.map_id] at hy⟩

theorem aux_lem_8716 {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [IsCentralScalar R M] {s : TrivSqZeroExt R M} (h : s.fst = 0) : IsNilpotent s :=
  ⟨2, by ext <;> simp [pow_two, h]⟩

theorem aeval_eq_of_mvpoly_alg_hom_lem_21 {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (x : Fin (r + 1) → R) (p : MvPolynomial (Fin (r + 1)) k) : aeval (fun i => φ (x i)) p = φ (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

def aux_sym_6262 (R : Type) [CommRing R] [Algebra k R] : DualNumber R →ₐ[k] DualNumber (DualNumber R) :=
  algHomDef_150 ((inlAlgHom k R R).comp (fstHom k R R)) (fun u => inl u.snd) (fun a b => by simp)
    (fun a b => by ext <;> simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem aux_eq_lem_4927 (R : Type) [CommRing R] [Algebra k R] (u : DualNumber R) :
    aux_sym_6262 (k := k) R u = inl (inl u.fst) + inr (inl u.snd) := rfl

def swap (R : Type) [CommRing R] [Algebra k R] : DualNumber (DualNumber R) →ₐ[k] DualNumber (DualNumber R) :=
  algHomDef_150 (algHomDef_150 ((fstHom k R R).comp (fstHom k (DualNumber R) (DualNumber R))) (fun s => s.snd.fst)
      (fun a b => by simp) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl']))
    (fun s => inl s.fst.snd + inr s.snd.snd) (fun a b => by ext <;> simp <;> ring)
    (fun a b => by ext <;> simp [eq_of_alg_hom_lem_192] <;> ring) (fun c => by ext <;> simp [algebraMap_eq_inl'])

theorem aux_eq_lem_133 (R : Type) [CommRing R] [Algebra k R] (s : DualNumber (DualNumber R)) :
    swap (k := k) R s = inl (inl s.fst.fst + inr s.snd.fst) + inr (inl s.fst.snd + inr s.snd.snd) := rfl

def algHomDef_102 (R : Type) [CommRing R] [Algebra k R] : DualNumber R →ₐ[k] DualNumber R :=
  algHomDef_150 (fstHom k R R) (fun u => -u.snd) (fun a b => by simp; ring) (fun a b => by simp; ring)
    (fun c => by simp [algebraMap_eq_inl'])

theorem aux_eq_lem_1946 (R : Type) [CommRing R] [Algebra k R] (u : DualNumber R) :
    algHomDef_102 (k := k) R u = inl u.fst + inr (-u.snd) := rfl

theorem alg_hom_lem_219 {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.aux_sym_6738 (0 : T.aux_sym_3628 k) o e) (ht : T.algHomDef_210 o e)
    {R : Type} [CommRing R] [Algebra k R] {m m' : Fin (r + 1) → R} {P Q : T.aux_sym_3628 (DualNumber R)}
    (hP : T.aux_sym_6738 P o fun a => inl (algebraMap k R (e a)) + inr (m a))
    (hQ : T.aux_sym_6738 Q o fun a => inl (algebraMap k R (e a)) + inr (m' a)) :
    T.aux_sym_6738 (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (m a - m' a) := by
  have hN : T.aux_sym_6738 (T.map (algHomDef_102 R) Q) o fun a => inl (algebraMap k R (e a)) + inr (-m' a) :=
    aux_lem_19846 T (T.aux_sym_8828 _ hQ) (by funext a; simp [aux_eq_lem_1946])
  have hz : Q + T.map (algHomDef_102 R) Q = 0 :=
    aux_eq_lem_11290 T (ht R m' (fun a => -m' a) Q _ hQ hN) (alg_hom_lem_40 T h0 _) (by funext a; ext <;> simp [algebraMap_eq_inl'])
  have h := ht R m (fun a => -m' a) P _ hP hN
  rw [← neg_eq_of_add_eq_zero_right hz, ← sub_eq_add_neg] at h
  exact aux_lem_19846 T h (by funext a; simp [sub_eq_add_neg])

theorem aux_lem_8320 {R : Type} [CommRing R] [Algebra k R] {P : T.aux_sym_3628 R} {j} {x : Fin (r + 1) → R}
    (hP : T.aux_sym_6738 P j x) (hj : ¬T.AuxStruct170 j) (Q : T.aux_sym_3628 R) (i) (y : Fin (r + 1) → R) : T.aux_sym_6738 Q i y := by
  have : Subsingleton R := not_nontrivial_iff_subsingleton.mp fun h => hj (T.aux_sym_4741 hP)
  obtain ⟨I, hI⟩ := T.isOpen Q i
  obtain ⟨z, hz⟩ := (hI R (AlgHom.id k R)).2 (Subsingleton.elim _ _)
  rw [T.map_id] at hz
  exact aux_lem_19846 T hz (Subsingleton.elim _ _)

end AuxNs3019.AuxNs3294.AuxNs5208
