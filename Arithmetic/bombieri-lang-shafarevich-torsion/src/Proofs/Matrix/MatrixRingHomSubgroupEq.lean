import Proofs.NumberField.NumberFieldMatrixFinrank24

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.aux_sym_5787
open AuxNs4536 CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open AuxNs4304 (AuxNs4899 AuxNs257 auxDef_9168)

section
variable {α β κ : Type}

theorem aux_eq_lem_5339 [Fintype β] (n : ℕ+) (x : Matrix α β aux_sym_6885) (y : Matrix β κ aux_sym_6885) : aux_sym_3555 n (x * y) = aux_sym_3555 n x * aux_sym_3555 n y :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp aux_sym_6885.subtype)

theorem zmod_eq_of_matrix_lem_7 (n : ℕ+) (a : Matrix α β ℤ) : aux_sym_3555 n (aux_sym_364 aux_sym_6885 a) = aux_sym_364 (ZMod n) a := by
  ext i j
  exact map_intCast ((Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp aux_sym_6885.subtype) _

theorem aux_eq_lem_15306 [Fintype β] [DecidableEq β] {x y : Matrix α β aux_sym_6885} (h : ∀ n p, aux_sym_3555 n x *ᵥ p = aux_sym_3555 n y *ᵥ p) : x = y := by
  ext i j n
  exact congrFun (congrFun (Matrix.ext_iff_mulVec.2 (h n)) i) j

theorem aux_sym_6487 (R : Type) [Ring R] [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) :
    (aux_sym_364 R a *ᵥ fun i => (m i : R)) = fun i => ((a *ᵥ m) i : R) := by
  funext i
  simp [mulVec, dotProduct]

theorem complex_eq_of_matrix_lem [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) (n : ℕ+) :
    (fun i => (((aux_sym_364 ℝ a *ᵥ fun i => (((m i / n : ℚ)) : ℝ)) i : ℝ) : ℂ)) = fun i => ((((a *ᵥ m) i / n : ℚ)) : ℂ) := by
  funext i
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

end

variable {K : aux_decl_563} {A B : AuxNs6036 K} {g g' : ℕ} {e : aux_sym_335 →+* ℂ}

def ad (P : AuxStruct92 A) : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A) := Additive.ofMul P

theorem inj : Function.Injective (SchemeGaloisNs.aux_sym_3628.map (aux_sym_7835 A) e rfl : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A) →+ _) :=
  AuxNs372.injective_of_ring_hom_lem_3 (aux_sym_4240.aux_sym_7528.aux_sym_3836 (aux_sym_7835 A)) e rfl

variable {Φ : aux_sym_2504 A g} {Φ' : aux_sym_2504 B g'} {F : AuxNs4899 (aux_sym_7835 A) e g} {F' : AuxNs4899 (aux_sym_7835 B) e g'}
  {φ : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A) →+ SchemeGaloisNs.AuxStruct92 (aux_sym_7835 B)} {a : Matrix (AuxNs257 g') (AuxNs257 g) ℤ}

theorem aux_lem_23477 (h : aux_sym_2331 F F' φ a)
    (t : ∀ (n : ℕ+) (m : AuxNs257 g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom)
    (t' : ∀ (n : ℕ+) (m : AuxNs257 g' → ℤ), Φ'.t n (ofAdd fun i => (m i : ZMod n)) = (F'.torsion fun i => m i / n).hom)
    (n : ℕ+) (p : AuxNs257 g → ZMod n) :
    φ (ad (Φ.t n (ofAdd p))) = ad (Φ'.t n (ofAdd (aux_sym_364 (ZMod n) a *ᵥ p))) := by
  choose m hm using fun i => ZMod.intCast_surjective (p i)
  obtain rfl : (fun i => (m i : ZMod n)) = p := funext hm
  have k : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n := inj (e := e) (by
    rw [h _ (fun i => ((m i / n : ℚ) : ℝ)) ((F.map_torsion _).trans (by simp only [Complex.ofReal_ratCast])),
      F'.map_torsion, complex_eq_of_matrix_lem])
  exact (congrArg (fun P => φ (ad P)) (t n m)).trans (k.trans (congrArg ad ((congrArg (fun q => Φ'.t n (ofAdd q))
    (aux_sym_6487 (ZMod n) a m)).trans (t' n _))).symm)

theorem aux_decl_3 (Φ : aux_sym_2504 A g) (s : AuxNs181 K) (n : ℕ+) (p) :
    aux_sym_7594 s • ad (Φ.t n (ofAdd p)) = ad (Φ.t n (ofAdd (aux_sym_3555 n (Φ.L.ρ s) *ᵥ p))) := Φ.law s n p

end aux_sym_9716.P.aux_sym_5787

open aux_sym_9716.P.aux_sym_5787 Matrix Multiplicative in
theorem aux_sym_9716.P.aux_sym_9307 (_ : aux_sym_9716.aux_sym_655) (lin : aux_sym_9716.aux_sym_556) : aux_sym_9716.auxDef_12972 := by
  intro K _ A B e g g' Φ Φ' ⟨F, j, _, t⟩ ⟨F', j', _, t'⟩ s a ha
  obtain ⟨l₁, l₂⟩ := lin K A B e g g' F F'
  obtain ⟨φ, p, r⟩ := l₁ a (by rw [← j, ← j']; exact ha.1)
  obtain ⟨a', c, r'⟩ := l₂ _ (AuxNs372.aux_sym_6446.aux_lem_33048 p (aux_sym_7594 s))
  refine ⟨a', ⟨by rw [j, j']; exact c, fun x hx => ?_⟩, aux_eq_lem_15306 fun n q => ?_⟩
  · obtain rfl := Subgroup.mem_bot.1 hx
    simp
  · have h1 := aux_lem_23477 r' t t' n (aux_sym_3555 n (Φ.L.ρ s) *ᵥ q)
    rw [← aux_decl_3 Φ s n q] at h1
    change aux_sym_7594 s • φ ((aux_sym_7594 s)⁻¹ • aux_sym_7594 s • ad (Φ.t n (ofAdd q))) = _ at h1
    rw [inv_smul_smul, aux_lem_23477 r t t', aux_decl_3] at h1
    have k := (Φ'.aux_sym_6437 n).1 h1
    rw [aux_eq_lem_5339, aux_eq_lem_5339, zmod_eq_of_matrix_lem_7, zmod_eq_of_matrix_lem_7, ← mulVec_mulVec, ← mulVec_mulVec]
    exact k
