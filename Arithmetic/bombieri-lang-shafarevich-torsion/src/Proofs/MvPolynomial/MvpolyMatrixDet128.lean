import Proofs.MvPolynomial.MvpolyMatrixDet25

noncomputable section

open MvPolynomial Topology aux_sym_4033
open Filter hiding map

namespace aux_sym_7646

abbrev aux_sym_123 (N : ℕ) (A : Type) [CommRing A] : Type := MvPolynomial (Fin N) A

abbrev aux_decl_973 (N n a : ℕ) (A : Type) [CommRing A] : Type := Fin N → (Fin a → Fin (n + 1) → Fin N) → aux_sym_123 N A

section Defs
variable {N n a : ℕ} {A J : Type} [CommRing A]

def aux_decl_279 (I : Ideal (aux_sym_123 N A)) : Ideal (aux_sym_123 N A) where
  carrier := {f | aux_sym_305 I f}
  add_mem' := fun {f g} hf hg l => by
    obtain ⟨u, hu⟩ := hf l
    obtain ⟨v, aux_sym_6589⟩ := hg l
    refine ⟨u + v, ?_⟩
    rw [show X l ^ (u + v) * (f + g) = X l ^ v * (X l ^ u * f) + X l ^ u * (X l ^ v * g) by ring]
    exact I.add_mem (I.mul_mem_left _ hu) (I.mul_mem_left _ aux_sym_6589)
  zero_mem' := fun _ => ⟨0, by simp⟩
  smul_mem' := fun c f hf l => by
    obtain ⟨u, hu⟩ := hf l
    refine ⟨u, ?_⟩
    rw [show X l ^ u * c • f = c * (X l ^ u * f) by rw [smul_eq_mul]; ring]
    exact I.mul_mem_left _ hu

def gen (G : J → aux_sym_123 N A) : Ideal (aux_sym_123 N A) := Ideal.span (Set.range G)

def aux_sym_10091 {B : Type} [CommRing B] (φ : A →+* B) (G : J → aux_sym_123 N A) : J → aux_sym_123 N B := fun j => map φ (G j)

def aux_sym_7508 (I : Ideal (aux_sym_123 N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) : Prop :=
  x ≠ 0 ∧ ∀ f ∈ I, eval₂ φ x f = 0

def AuxNs564 (I : Ideal (aux_sym_123 N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) (w : Fin (n + 1) → Fin N → k) :
    Prop := LinearIndependent k w ∧ (Submodule.span k (Set.range w) : Set (Fin N → k)) = aux_decl_207 I φ x

def Val (e : ℕ) (γ : aux_decl_973 N n a A) {k : Type} [CommRing k] (φ : A →+* k) (x : Fin N → k) (w : Fin (n + 1) → Fin N → k)
    (c : k) : Prop := ∀ l S, eval₂ φ x (γ l S) = c * x l ^ e * ∏ t, (Matrix.of fun i j => w i (S t j)).det

def AuxNs257 (c : ℕ) (G : J → aux_sym_123 N A) : Prop := ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), aux_sym_7508 (gen G) φ x →
  ∃ (ι : Fin c → J) (κ : Fin c → Fin N), eval₂ φ x (aux_sym_14 G ι κ) ≠ 0

def ringHomEvalDef_3 (c : ℕ) (G : J → aux_sym_123 N A) : Prop := ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k),
  aux_sym_7508 (gen G) φ x → ∃ (ι : Fin c → J) (κ : Fin c → Fin N) (h : aux_sym_123 N A), (∀ j, h * G j ∈ gen (G ∘ ι)) ∧
    eval₂ φ x (h * aux_sym_14 G ι κ) ≠ 0

def AuxNs4866 (I : Ideal (aux_sym_123 N A)) : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : A →+* k) (l : Fin N → k),
  (∀ x, aux_sym_7508 I φ x → ∑ i, l i * x i = 0) → l = 0

def auxDef_2101 (n d a b : ℕ) (G : J → aux_sym_123 N A) : Prop := (∀ j, (G j).IsHomogeneous d) ∧ ringHomEvalDef_3 (N - (n + 1)) G ∧
  ∃ e γ, AuxNs3658 n a b e (gen G) γ

def submoduleDef_8 (n d a b : ℕ) (G : J → aux_sym_123 N A) : Prop := auxDef_2101 n d a b G ∧ AuxNs4866 (gen G) ∧ mvpolyIdealDef_45 (aux_decl_279 (gen G)) ∧
  ∀ f ∈ aux_decl_279 (gen G), f.IsHomogeneous d → f ∈ Submodule.span A (Set.range G)

def aux_decl_801 {c : ℕ} (G : Fin c → aux_sym_123 N A) (κ : Fin c → Fin N) (j : Fin N) (f : aux_sym_123 N A) : aux_sym_123 N A :=
  aux_sym_14 (Fin.cons f G : Fin (c + 1) → aux_sym_123 N A) id (Fin.cons j κ)

def rel {c : ℕ} (e : ℕ) (γ : aux_decl_973 N n a A) (G : Fin c → aux_sym_123 N A) (κ : Fin c → Fin N) (μ : Fin (n + 1) → Fin N)
    (l l' : Fin N) (S S' : Fin a → Fin (n + 1) → Fin N) : aux_sym_123 N A :=
  X l' ^ e * (∏ t, (Matrix.of fun i j => aux_decl_801 G κ (μ i) (X (S' t j))).det) * γ l S -
    X l ^ e * (∏ t, (Matrix.of fun i j => aux_decl_801 G κ (μ i) (X (S t j))).det) * γ l' S'

def aux_sym_57 (G ξ : J → aux_sym_123 N A) : Prop := ∃ (e : ℕ) (g : Fin N → Fin N → aux_sym_123 N A), (∀ i l, (g i l).IsHomogeneous (e + 1)) ∧
  (∀ i l l', aux_sym_305 (gen G) (X l' ^ e * g i l - X l ^ e * g i l')) ∧
    ∀ j l, aux_sym_305 (gen G) (∑ i, pderiv i (G j) * g i l - X l ^ e * ξ j)

def ringHomDef_177 (A : Type) [CommRing A] (P : ∀ (L : Type) [Field L], (A →+* L) → Prop) : Prop :=
  ∃ u : A, u ≠ 0 ∧ ∀ (L : Type) [Field L] (φ : A →+* L), φ u ≠ 0 → P L φ

def finrankIdealDef_2 {L : Type} [Field L] (I : Ideal (aux_sym_123 N L)) (k : ℕ) : ℕ :=
  Module.finrank L ↥(I.restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k)

end Defs

def idealRingHomEvalDef_2 : Prop := ∀ (N : ℕ) (A : Type) [CommRing A] (I : Ideal (aux_sym_123 N A)), I ≤ aux_decl_279 I ∧ aux_decl_279 (aux_decl_279 I) = aux_decl_279 I ∧
  (∀ I', I ≤ I' → aux_decl_279 I ≤ aux_decl_279 I') ∧
  (∀ (k : Type) [Field k] (φ : A →+* k) x, (aux_sym_7508 (aux_decl_279 I) φ x ↔ aux_sym_7508 I φ x) ∧ (aux_sym_7508 I φ x → aux_decl_207 (aux_decl_279 I) φ x = aux_decl_207 I φ x)) ∧
  (∀ f, (∀ (k : Type) [Field k] (φ : A →+* k) x, aux_sym_7508 I φ x → eval₂ φ x f = 0) → ∀ l, ∃ e : ℕ, (X l * f) ^ e ∈ I) ∧
  (∀ n a b e γ, AuxNs3658 n a b e (aux_decl_279 I) γ ↔ AuxNs3658 n a b e I γ) ∧
  (∀ (B : Type) [CommRing B] (ψ : A →+* B), (aux_decl_279 I).map (map ψ) ≤ aux_decl_279 (I.map (map ψ)) ∧
    (∀ (k : Type) [Field k] (φ : B →+* k) x, (aux_sym_7508 (I.map (map ψ)) φ x ↔ aux_sym_7508 I (φ.comp ψ) x) ∧
      (aux_sym_7508 I (φ.comp ψ) x → aux_decl_207 (I.map (map ψ)) φ x = aux_decl_207 I (φ.comp ψ) x)) ∧
    (∀ n a b e γ, AuxNs3658 n a b e I γ → AuxNs3658 n a b e (I.map (map ψ)) fun l S => map ψ (γ l S)) ∧
    (AuxNs4866 I → AuxNs4866 (I.map (map ψ))) ∧ ∀ n d a b, AuxNs6188 n d a b I → AuxNs6188 n d a b (aux_decl_279 (I.map (map ψ))))

def mvpolyRingHomEvalDef_6 : Prop := ∀ (N : ℕ) (A J : Type) [CommRing A] [Fintype J] (G : J → aux_sym_123 N A),
  (∀ (k : Type) [Field k] (φ : A →+* k) x, (aux_sym_7508 (gen G) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ φ x (G j) = 0) ∧ (aux_sym_7508 (gen G) φ x →
    (∀ w, w ∈ aux_decl_207 (gen G) φ x ↔ ∀ j, ∑ i, eval₂ φ x (pderiv i (G j)) * w i = 0) ∧
    ∀ (n : ℕ) (w : Fin (n + 1) → Fin N → k), AuxNs564 (gen G) φ x w → n + 1 ≤ N ∧
      (∃ (ι : Fin (N - (n + 1)) → J) (κ : _), eval₂ φ x (aux_sym_14 G ι κ) ≠ 0) ∧
      ∀ (ι : Fin (N - (n + 1) + 1) → J) (κ : _), eval₂ φ x (aux_sym_14 G ι κ) = 0)) ∧
  (∀ d : J → ℕ, (∀ j, (G j).IsHomogeneous (d j)) → (∀ f ∈ gen G, ∀ k, homogeneousComponent k f ∈ gen G) ∧
    (∀ f ∈ aux_decl_279 (gen G), ∀ k, homogeneousComponent k f ∈ aux_decl_279 (gen G)) ∧ ∀ f ∈ gen G, ∀ k, f.IsHomogeneous k →
      ∃ q : J → aux_sym_123 N A, (∀ j, (q j).IsHomogeneous (k - d j) ∧ (k < d j → q j = 0)) ∧ f = ∑ j, q j * G j) ∧
  (∀ d c, (∀ j, (G j).IsHomogeneous d) → ∀ (ι : Fin c → J) κ, (aux_sym_14 G ι κ).IsHomogeneous (c * (d - 1))) ∧
  ∀ (B : Type) [CommRing B] (ψ : A →+* B), gen (aux_sym_10091 ψ G) = (gen G).map (map ψ) ∧
    (∀ c (ι : Fin c → J) κ, aux_sym_14 (aux_sym_10091 ψ G) ι κ = map ψ (aux_sym_14 G ι κ)) ∧
    (∀ c, (AuxNs257 c G → AuxNs257 c (aux_sym_10091 ψ G)) ∧ (ringHomEvalDef_3 c G → ringHomEvalDef_3 c (aux_sym_10091 ψ G))) ∧
    ∀ n d a b, auxDef_2101 n d a b G → auxDef_2101 n d a b (aux_sym_10091 ψ G)

def linearMapIdealAlgHomDef : Prop := ∀ (N : ℕ) (K L : Type) [Field K] [Field L] [Algebra K L] (I : Ideal (aux_sym_123 N K)),
  (I.map (map (algebraMap K L))).comap (map (algebraMap K L)) = I ∧
  aux_decl_279 (I.map (map (algebraMap K L))) = (aux_decl_279 I).map (map (algebraMap K L)) ∧
  ∀ (ι κ : Type) [Fintype ι] (M : κ → ι → aux_sym_123 N K) (g : ι → aux_sym_123 N L) (π : L →ₗ[K] K),
    (∀ j, ∑ i, map (algebraMap K L) (M j i) * g i ∈ I.map (map (algebraMap K L))) →
      ∃ g' : ι → aux_sym_123 N K, (∀ i α, (g' i).coeff α = π ((g i).coeff α)) ∧ ∀ j, ∑ i, M j i * g' i ∈ I

def matrixIdealRingHomDef_3 : Prop := ∀ (N : ℕ) (A : Type) [CommRing A] (I : Ideal (aux_sym_123 N A)) (g : GL (Fin N) A), move 1 I = I ∧
  (∀ f, subst g.val f ∈ move g I ↔ f ∈ I) ∧ (∀ h, move h (move g I) = move (g * h) I) ∧
  aux_decl_279 (move g I) = move g (aux_decl_279 I) ∧ (∀ (J : Type) (G : J → aux_sym_123 N A), gen (fun j => subst g.val (G j)) = move g (gen G)) ∧
  (∀ (B : Type) [CommRing B] (ψ : A →+* B), (move g I).map (map ψ) = move (Matrix.GeneralLinearGroup.map ψ g) (I.map (map ψ))) ∧
  (∀ (k : Type) [Field k] (φ : A →+* k) x, (aux_sym_7508 (move g I) φ x ↔ aux_sym_7508 I φ ((g.val.map φ).mulVec x)) ∧
    ∀ w, w ∈ aux_decl_207 (move g I) φ x ↔ (g.val.map φ).mulVec w ∈ aux_decl_207 I φ ((g.val.map φ).mulVec x)) ∧
  (AuxNs4866 I → AuxNs4866 (move g I)) ∧ (aux_decl_279 I = I → mvpolyIdealDef_45 I → mvpolyIdealDef_45 (move g I))

def matrixIdealRingHomDef_2 : Prop := ∀ (N n a b : ℕ) (A : Type) [CommRing A] (I : Ideal (aux_sym_123 N A)) (g : GL (Fin N) A),
  (∀ e γ, AuxNs3658 n a b e I γ → ∃ e' γ', AuxNs3658 n a b e' (move g I) γ' ∧
    ∀ (k : Type) [Field k] (φ : A →+* k) x (w : Fin (n + 1) → Fin N → k) c,
      Val e γ φ ((g.val.map φ).mulVec x) (fun i => (g.val.map φ).mulVec (w i)) c → Val e' γ' φ x w c) ∧
  ∀ d, AuxNs6188 n d a b I → AuxNs6188 n d a b (move g I)

def auxDef_14201 : Prop := ∀ (N c : ℕ) (A J J' : Type) [CommRing A] [Fintype J] [Fintype J'] (G : J → aux_sym_123 N A)
  (G' : J' → aux_sym_123 N A) (g : GL (Fin N) A), gen G' = move g (gen G) →
    (AuxNs257 c G → AuxNs257 c G') ∧ (ringHomEvalDef_3 c G → ringHomEvalDef_3 c G')

def AuxNs1834 : Prop := ∀ (N c : ℕ) (A : Type) [CommRing A] (G : Fin c → aux_sym_123 N A) (κ : Fin c → Fin N) (j : Fin N),
  (∀ f, aux_decl_801 G κ j f = ∑ i, pderiv i f * aux_decl_801 G κ j (X i)) ∧ (∀ i, aux_decl_801 G κ j (G i) = 0) ∧
  (∀ i, i ∉ Set.range κ → aux_decl_801 G κ j (X i) = if i = j then aux_sym_14 G id κ else 0) ∧
  (∀ d, (∀ i, (G i).IsHomogeneous d) → ∀ i, (aux_decl_801 G κ j (X i)).IsHomogeneous (c * (d - 1))) ∧
  ∀ (B : Type) [CommRing B] (ψ : A →+* B) f, aux_decl_801 (aux_sym_10091 ψ G) κ j (map ψ f) = map ψ (aux_decl_801 G κ j f)

def AuxNs1114 : Prop := ∀ (N c : ℕ) (k : Type) [Field k] (G : Fin c → aux_sym_123 N k) (κ : Fin c → Fin N) (x : Fin N → k),
  (∀ i, eval x (G i) = 0) → eval x (aux_sym_14 G id κ) ≠ 0 →
  (∀ (f : aux_sym_123 N k) (r : ℕ), ∃ q : aux_sym_123 N k, (∀ α ∈ q.support, α.degree < r ∧ ∀ i, α (κ i) = 0) ∧
    f - aeval (fun i => X i - C (x i)) q ∈ gen G ⊔ RingHom.ker (eval x) ^ r) ∧
  ∀ (I : Ideal (aux_sym_123 N k)) f, (∀ r : ℕ, f ∈ I ⊔ RingHom.ker (eval x) ^ r) → ∃ h, eval x h ≠ 0 ∧ h * f ∈ I

def idealEvalDef : Prop := ∀ (N c : ℕ) (k : Type) [Field k] (G : Fin c → aux_sym_123 N k) (κ : Fin c → Fin N) (x : Fin N → k),
  (∀ i, eval x (G i) = 0) → eval x (aux_sym_14 G id κ) ≠ 0 →
    ∃ P : Ideal (aux_sym_123 N k), P.IsPrime ∧ ∀ f, f ∈ P ↔ ∃ h, eval x h ≠ 0 ∧ h * f ∈ gen G

def AuxNs320 : Prop := ∀ (N c : ℕ) (k J : Type) [Field k] [Fintype J] (G : J → aux_sym_123 N k), ringHomEvalDef_3 c G → ∀ f,
  (∀ (K : Type) [Field K] [IsAlgClosed K] (φ : k →+* K), (∀ x, aux_sym_7508 (gen G) φ x → eval₂ φ x f = 0) → aux_sym_305 (gen G) f)

def AuxNs48 : Prop := ∀ (N c : ℕ) (k J : Type) [Field k] [CharZero k] [Fintype J] (G : J → aux_sym_123 N k), AuxNs257 c G →
  (∀ (ι : Fin (c + 1) → J) κ, aux_sym_305 (gen G) (aux_sym_14 G ι κ)) → ringHomEvalDef_3 c G

def ringHomEvalDef_4 : Prop := ∀ (N n a b e : ℕ) (A J : Type) [CommRing A] [Fintype J] (G : J → aux_sym_123 N A) (γ : aux_decl_973 N n a A),
  ringHomEvalDef_3 (N - (n + 1)) G → n + 1 ≤ N → (∀ l S, (γ l S).IsHomogeneous (e + a * (n + 1) + b)) →
    (AuxNs3658 n a b e (gen G) γ ↔ ∀ (k : Type) [Field k] (φ : A →+* k) x, aux_sym_7508 (gen G) φ x →
      (∃ l S, eval₂ φ x (γ l S) ≠ 0) ∧
        ∀ (ι : Fin (N - (n + 1)) → J) κ μ l l' S S', eval₂ φ x (rel e γ (G ∘ ι) κ μ l l' S S') = 0)

def auxDef_4815 : Prop := ∀ (N : ℕ) (A J L : Type) [CommRing A] [Fintype J] [Field L] (G : J → aux_sym_123 N A) (d : J → ℕ)
  (φ : A →+* L), (∀ j, (G j).IsHomogeneous (d j)) → (∀ (k : Type) [Field k] (ψ : L →+* k) x, ¬ aux_sym_7508 (gen G) (ψ.comp φ) x) →
    ∃ (u : A) (e : ℕ), φ u ≠ 0 ∧ ∀ l : Fin N, (C u : aux_sym_123 N A) * (X l : aux_sym_123 N A) ^ e ∈ gen G

def sumDef_155 : Prop := ∀ (N : ℕ) (A J ι κ : Type) [CommRing A] [IsDomain A] [Fintype J] [Fintype ι] [Fintype κ]
  (G : J → aux_sym_123 N A) (d : J → ℕ) (M : κ → ι → aux_sym_123 N A) (r : ι → ℕ), (∀ j, (G j).IsHomogeneous (d j)) →
  ∃ (q : ℕ) (z : Fin q → ι → aux_sym_123 N A), (∀ t, (∀ i, (z t i).IsHomogeneous (r i)) ∧ ∀ j, ∑ i, M j i * z t i ∈ gen G) ∧
    ringHomDef_177 A fun L _ φ => ∀ g : ι → aux_sym_123 N L, (∀ i, (g i).IsHomogeneous (r i)) →
      (∀ j, ∑ i, map φ (M j i) * g i ∈ gen (aux_sym_10091 φ G)) → ∃ c : Fin q → L, ∀ i, g i = ∑ t, C (c t) * map φ (z t i)

def aux_sym_311 : Prop := ∀ (N : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [Field E] [Algebra A E] [IsFractionRing A E]
  [Fintype J] (G : J → aux_sym_123 N A) (d : J → ℕ), (∀ j, (G j).IsHomogeneous (d j)) →
    ringHomDef_177 A fun _ _ φ => ∀ k, finrankIdealDef_2 (gen (aux_sym_10091 φ G)) k = finrankIdealDef_2 (gen (aux_sym_10091 (algebraMap A E) G)) k

def AuxNs1717 : Prop := ∀ (N : ℕ) (E J : Type) [Field E] [CharZero E] [Fintype J] (G : J → aux_sym_123 N E) (d : J → ℕ),
  (∀ j, (G j).IsHomogeneous (d j)) → ∃ (l : Fin N → ℤ) (e : ℕ), ∀ k ≥ e, ∀ f : aux_sym_123 N E, f.IsHomogeneous k →
    (∑ i, C (l i : E) * X i) * f ∈ gen G → f ∈ gen G

def idealDef_101 {N : ℕ} {L : Type} [Field L] (e₀ : ℕ) (I : Ideal (aux_sym_123 N L)) : Prop := ∀ k ≥ e₀,
  (∀ f : aux_sym_123 N L, f.IsHomogeneous k → aux_sym_305 I f → f ∈ I) ∧ ∀ (e : ℕ) (g : Fin N → aux_sym_123 N L),
    (∀ l, (g l).IsHomogeneous (e + k)) → (∀ l l', aux_sym_305 I (X l' ^ e * g l - X l ^ e * g l')) →
      ∃ f : aux_sym_123 N L, f.IsHomogeneous k ∧ ∀ l, aux_sym_305 I (g l - X l ^ e * f)

def idealDef_5 : Prop := ∀ (N e : ℕ) (L : Type) [Field L] (I : Ideal (aux_sym_123 N L)) (l l' : aux_sym_123 N L), l.IsHomogeneous 1 →
  l'.IsHomogeneous 1 → (∀ f ∈ I, ∀ k, homogeneousComponent k f ∈ I) →
  (∀ k ≥ e, ∀ f : aux_sym_123 N L, f.IsHomogeneous k → (l * f ∈ I → f ∈ I) ∧
    (l' * f ∈ I ⊔ Ideal.span {l} → f ∈ I ⊔ Ideal.span {l})) → idealDef_101 e I

def aux_sym_8954 : Prop := ∀ (N : ℕ) (A J : Type) [CommRing A] [IsDomain A] [CharZero A] [Fintype J] (G : J → aux_sym_123 N A) (d : J → ℕ),
  (∀ j, (G j).IsHomogeneous (d j)) → ∃ e₀, ringHomDef_177 A fun _ _ φ => idealDef_101 e₀ (gen (aux_sym_10091 φ G))

def algHomDef_259 : Prop := ∀ (N n d a b : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → aux_sym_123 N A), (∀ j, (G j).IsHomogeneous d) →
    ringHomDef_177 A fun _ _ φ => auxDef_2101 n d a b (aux_sym_10091 φ G) → auxDef_2101 n d a b (aux_sym_10091 (algebraMap A E) G)

def auxDef_5801 : Prop := ∀ (N c d : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → aux_sym_123 N A), (∀ j, (G j).IsHomogeneous d) →
    ringHomDef_177 A fun _ _ φ => ringHomEvalDef_3 c (aux_sym_10091 φ G) → ringHomEvalDef_3 c (aux_sym_10091 (algebraMap A E) G)

def algHomDef_161 : Prop := ∀ (N n d a b : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → aux_sym_123 N A), (∀ j, (G j).IsHomogeneous d) →
    ringHomDef_177 A fun _ _ φ => submoduleDef_8 n d a b (aux_sym_10091 φ G) → submoduleDef_8 n d a b (aux_sym_10091 (algebraMap A E) G)

def submoduleRingHomDef : Prop := ∀ (N n d a b : ℕ) (K J : Type) [Field K] [Fintype J] (G : J → aux_sym_123 N K), submoduleDef_8 n d a b G →
  (∀ (L : Type) [Field L] (φ : K →+* L), submoduleDef_8 n d a b (aux_sym_10091 φ G)) ∧ ∀ (G' : J → aux_sym_123 N K) (g : GL (Fin N) K),
    Submodule.span K (Set.range G') = Submodule.span K (Set.range fun j => subst g.val (G j)) → submoduleDef_8 n d a b G'

def ringHomDef_46 : Prop := ∀ (N n d a b : ℕ) (E J : Type) [Field E] [Fintype J] (G₀ : J → aux_sym_123 N E), auxDef_2101 n d a b G₀ →
  ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E) (G : J → aux_sym_123 N A), Function.Injective ι →
    T ⊆ Set.range ι → aux_sym_10091 ι G = G₀ → auxDef_2101 n d a b G

def ringHomDef_21 : Prop := ∀ (N : ℕ) (E J : Type) [Field E] [Fintype J] (G₀ : J → aux_sym_123 N E), AuxNs4866 (gen G₀) →
  ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E) (G : J → aux_sym_123 N A), Function.Injective ι →
    T ⊆ Set.range ι → aux_sym_10091 ι G = G₀ → AuxNs4866 (gen G)

def AuxNs4601 : Prop := ∀ (N d p : ℕ) (E J : Type) [Field E] [CharZero E] [Fintype J] (G₀ : J → aux_sym_123 N E)
  (h_step_30717 : Fin p → J → aux_sym_123 N E), (∀ j, (G₀ j).IsHomogeneous d ∧ ∀ i, (h_step_30717 i j).IsHomogeneous d) →
  (∀ v : Fin p → E, aux_sym_57 G₀ (∑ i, v i • h_step_30717 i) → v = 0) →
  ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E) (G : J → aux_sym_123 N A) (ξ : Fin p → J → aux_sym_123 N A),
    Function.Injective ι → T ⊆ Set.range ι → aux_sym_10091 ι G = G₀ → (∀ i, aux_sym_10091 ι (ξ i) = h_step_30717 i) →
      ∀ (L : Type) [Field L] (φ : A →+* L) (v : Fin p → L), aux_sym_57 (aux_sym_10091 φ G) (∑ i, v i • aux_sym_10091 φ (ξ i)) → v = 0

def submoduleIdealDef_2 : Prop := ∀ (N n d a b : ℕ) (K J : Type) [Field K] [CharZero K] [Fintype J] (I : Ideal (aux_sym_123 N K))
  (G : J → aux_sym_123 N K), AuxNs6188 n d a b I → mvpolyIdealDef_45 I →
  (∀ f, f ∈ Submodule.span K (Set.range G) ↔ f ∈ I ∧ f.IsHomogeneous d) → submoduleDef_8 n d a b G ∧ aux_decl_279 (gen G) = I

def AuxStruct121 : Prop := ∀ (N c : ℕ) (G : Fin c → aux_sym_7951 N) (κ : Fin c → Fin N) (x : Fin N → ℂ), (∀ i, eval x (G i) = 0) →
  eval x (aux_sym_14 G id κ) ≠ 0 → ∃ σ : (Fin N → ℂ) → Fin N → ℂ, AnalyticAt ℂ σ x ∧ ∀ᶠ y in 𝓝 x,
    (∀ i, eval (σ y) (G i) = 0) ∧ (∀ i, i ∉ Set.range κ → σ y i = y i) ∧ ((∀ i, eval y (G i) = 0) → σ y = y)

def auxDef_3593 : Prop := ∀ (N c : ℕ) (G : Fin c → aux_sym_7951 N) (κ : Fin c → Fin N) (x : Fin N → ℂ) (f g : aux_sym_7951 N)
  (y : (Fin N → ℂ) → ℂ), (∀ i, eval x (G i) = 0) → eval x (aux_sym_14 G id κ) ≠ 0 → AnalyticAt ℂ y x →
  (∀ᶠ z in 𝓝 x, (∀ i, eval z (G i) = 0) → eval z f = eval z g * y z) →
    ∃ u f' : aux_sym_7951 N, eval x u ≠ 0 ∧ u * f - f' * g ∈ gen G

def idealComplexNormDef : Prop := ∀ (N : ℕ) (P : Ideal (aux_sym_7951 N)) (u : aux_sym_7951 N) (y : (Fin N → ℂ) → ℂ) (B : ℝ) (k : ℕ), P.IsPrime →
  u ∉ P → complexAnalyticEventuallyDef_19 {x | (∀ f ∈ P, eval x f = 0) ∧ eval x u ≠ 0} y →
  (∀ x, (∀ f ∈ P, eval x f = 0) → eval x u ≠ 0 → ‖y x‖ ≤ B * (1 + ‖x‖) ^ k) →
    ∃ f g : aux_sym_7951 N, g ∉ P ∧ ∀ x, (∀ f ∈ P, eval x f = 0) → eval x f = eval x g * y x

def complexNormEvalDef : Prop := ∀ (N c k : ℕ) (J : Type) [Fintype J] (G : J → aux_sym_7951 N) (y : (Fin N → ℂ) → ℂ) (B : ℝ),
  ringHomEvalDef_3 c G → complexAnalyticEventuallyDef_19 (aux_decl_194 G) y → (∀ x ∈ aux_decl_194 G, ‖y x‖ ≤ B * (1 + ‖x‖) ^ k) → ∀ x ∈ aux_decl_194 G,
    ∃ u f : aux_sym_7951 N, eval x u ≠ 0 ∧ ∀ z ∈ aux_decl_194 G, eval z f = eval z u * y z

def mvpolyComplexEvalDef_35 : Prop := ∀ (N c d : ℕ) (J : Type) [Fintype J] (G ξ : J → aux_sym_7951 N) (Y : Fin N → (Fin N → ℂ) → ℂ),
  (∀ j, (G j).IsHomogeneous d) → ringHomEvalDef_3 c G → (∀ i, complexAnalyticEventuallyDef_19 (aux_decl_194 G) (Y i)) →
  (∀ x ∈ aux_decl_194 G, (∀ i (t : ℂ), t ≠ 0 → Y i (t • x) = t * Y i x) ∧
    ∀ j, ∑ i, eval x (pderiv i (G j)) * Y i x = eval x (ξ j)) → aux_sym_57 G ξ

end aux_sym_7646
