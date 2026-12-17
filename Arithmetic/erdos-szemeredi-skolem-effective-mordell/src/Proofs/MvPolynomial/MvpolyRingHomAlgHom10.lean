module
public import Proofs.MvPolynomial.MvpolyDetSubmoduleDefs

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

open MvPolynomial

def AuxNs400.mvpolyDef_317 {k : Type} [Field k] {𝒮 : AuxNs1802 k} {R : Type} [CommRing R]
    [Algebra k R] (M : AuxNs400 𝒮 R) (p : ℕ) (P : 𝒮.AuxNs214 → 𝒮.Frame → MvPolynomial 𝒮.Coord R) :
    Prop :=
  ∃ (δ : M.fld_850 → R) (h_step_16134 : 𝒮.Frame → Fin 𝒮.dim → M.aux_sym_3970.aux_sym_4531)
    (ϖ : 𝒮.Frame → 𝒮.Coord → Fin 𝒮.dim → M.aux_sym_3970.aux_sym_4531), AuxNs1965 p M.aux_sym_3970.base 1 δ ∧
    (∀ f, M.aux_sym_3970.auxDef_13043 p (M.aux_sym_9004 f) δ (h_step_16134 f) (ϖ f)) ∧
    ∀ l f, P l f = M.aux_sym_9223.polynomial l.1 l.2 (h_step_16134 f) (ϖ f)

def AuxStruct20.auxDef_1948 {k : Type} [Field k] {𝒮 : AuxNs1802 k} (𝒜 : AuxStruct20 𝒮) (p : ℕ)
    (P : 𝒮.AuxNs214 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red) : Prop :=
  𝒜.gen.mvpolyDef_317 p (fun l f => map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen) (P l f)) ∧
    ∀ a, (𝒜.loc a).mvpolyDef_317 p fun l f => map ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) (P l f)

def AuxNs5208 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : aux_sym_2482 g n n' ι B S R K) (ε : R)
    (δ : B → R), AuxNs1965 p 𝒟.base ε δ → ∃ ϖ, 𝒟.AuxNs664 p ε δ ϖ

theorem aux_lem_6222 (h : primeDef_15) (h' : primeDef_148) : AuxNs5208 := by
  intro p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ hδ
  obtain ⟨δ', aux_sym_5513⟩ := h p g n n' ι B S R K 𝒟 ε δ hδ
  exact h' p g n n' ι B S R K 𝒟 ε δ δ' aux_sym_5513

def primeDef_140 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒮 : AuxNs1802 k) (R : Type)
    [CommRing R] [Nontrivial R] [Algebra k R] (M : AuxNs400 𝒮 R), ∃ P, M.mvpolyDef_317 p P

def auxDef_1763 : Prop := ringHomAlgHomPrimeDef_6 → ringHomPrimeSumDef → AuxNs5208 → primeDef_140

def mvpolyRingHomAlgHomDef_15 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : AuxNs1802 k)
    (R : Type) [CommRing R] [Nontrivial R] [Algebra k R] (M : AuxNs400 𝒮 R)
    (P : 𝒮.AuxNs214 → 𝒮.Frame → MvPolynomial 𝒮.Coord R) (l : 𝒮.AuxNs214) (f : 𝒮.Frame)
    (Q : MvPolynomial 𝒮.Coord R) (κ : R), M.mvpolyDef_317 p P →
    IsUnit (M.coord (𝒮.red (𝒮.jacobian f))) →
    (∀ δ ϖ, AuxNs1965 p M.aux_sym_3970.base 1 δ → M.aux_sym_3970.AuxNs664 p 1 δ ϖ →
      eval (fun i => δ (algebraMap _ _ (𝒮.frame f i))) Q =
        κ * M.coord (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * M.aux_sym_9223.auxDef_11137 (RingHom.id R)
          l.1 l.2 fun a => M.aux_sym_9223.aux_sym_77 (RingHom.id R) (ϖ a)) → Q = C κ * P l f

def auxDef_11847 : Prop :=
  ringHomPrimeSumDef → AuxNs5208 → auxDef_196 → mvpolyAlgHomEvalDef → mvpolyRingHomAlgHomDef_15

def AuxNs279 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : AuxNs1802 k)
    (𝒜 : AuxStruct20 𝒮), ∃ P, 𝒜.auxDef_1948 p P

def AuxNs4548 : Prop := primeDef_140 → mvpolyRingHomAlgHomDef_15 → auxDef_196 → AuxNs279

def mvpolyRingHomPrimeDef_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : AuxNs1802 k)
    (𝒜 : AuxStruct20 𝒮) (P : 𝒮.AuxNs214 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.auxDef_1948 p P →
    ∀ (t : kˣ) (z : k) l f,
      eval₂ (C.comp ((𝒜.aux_sym_930 t).alg_hom_fld_27 : 𝒮.Red →+* 𝒮.Red))
        (fun i => (t : k) ^ p • X i + C (z • 𝒮.red (𝒮.frame f i) ^ p)) (P l f) =
          (t : k) ^ 𝒮.aux_sym_257 p • P l f

def auxDef_4445 : Prop := primeDef_185 → auxDef_196 → mvpolyRingHomAlgHomDef_15 → mvpolyRingHomPrimeDef_6

def mvpolyRingHomPrimeDef_9 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : AuxNs1802 k)
    (𝒜 : AuxStruct20 𝒮) (P : 𝒮.AuxNs214 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.auxDef_1948 p P →
    ∀ l f, (P l f).totalDegree ≤ 𝒮.dim ∧
      (∀ I : 𝒮.Coord →₀ ℕ, (P l f).coeff I = 0 ∨
        ∃ d : ℕ, (d : ℤ) + p * (I.degree : ℕ) = 𝒮.aux_sym_257 p ∧ (P l f).coeff I ∈ 𝒮.grade d) ∧
      ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (z : A),
        eval₂ x (fun i => t i + z * x (𝒮.red (𝒮.frame f i)) ^ p) (P l f) = eval₂ x t (P l f)

def auxDef_2056 : Prop :=
  mvpolyMatrixDetDef_17 → submoduleAlgHomDef_9 → auxDef_13974 → mvpolyRingHomPrimeDef_6 → mvpolyRingHomPrimeDef_9

def mvpolyRingHomPrimeDef_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒮 : AuxNs1802 k)
    (𝒜 : AuxStruct20 𝒮) (P : 𝒮.AuxNs214 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.auxDef_1948 p P →
    ∀ l (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A), 𝒜.AuxNs295 x →
      AuxNs1965 p (x.comp 𝒮.red) 1 δ → ∀ f f',
        x (𝒮.red (𝒮.jacobian f')) ^ (p * 𝒮.dim) * 𝒮.aux_sym_42 x δ f (P l f) =
          x (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * 𝒮.aux_sym_42 x δ f' (P l f')

def auxDef_10368 : Prop := ringHomAlgHomPrimeDef_6 → ringHomPrimeEvalDef → mvpolyRingHomPrimeDef_5

def mvpolyRingHomPrimeDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒮 : AuxNs1802 k)
    (𝒜 : AuxStruct20 𝒮) (P : 𝒮.AuxNs214 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.auxDef_1948 p P →
    ∀ (A : Type) [Field A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (f : 𝒮.Frame), 𝒜.AuxNs315 x →
      x (𝒮.red (𝒮.jacobian f)) ≠ 0 → ∃ l, eval₂ x t (P l f) ≠ 0

def auxDef_7520 : Prop := mvpolyLinIndepRingHomDef → mvpolyRingHomPrimeDef

def auxDef_8285 : Prop := sumDef_35 → mvpolyEvalDef_7 → ringHomAlgHomPrimeDef_4

theorem aux_lem_15884 (h₁ : AuxNs279) (h₂ : mvpolyRingHomPrimeDef_9) (h₃ : mvpolyRingHomPrimeDef_5)
    (h₄ : mvpolyRingHomPrimeDef) : mvpolyEvalDef_7 := by
  intro p _ k _ _ _ 𝒮 𝒜
  obtain ⟨P, hP⟩ := h₁ p k 𝒮 𝒜
  exact ⟨P, fun l => ⟨fun f => (h₂ p k 𝒮 𝒜 P hP l f).1, fun f => (h₂ p k 𝒮 𝒜 P hP l f).2.1,
    fun f => (h₂ p k 𝒮 𝒜 P hP l f).2.2, h₃ p k 𝒮 𝒜 P hP l⟩, h₄ p k 𝒮 𝒜 P hP⟩

end aux_sym_5167.aux_sym_6953.AuxNs60
