import Proofs.NumberField.NumberFieldMatrixFinrank24
import Proofs.Scheme.SchemeRingHomAlgHom2

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.AuxNs5748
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

theorem aux_eq_lem_17 [Fintype α] [Fintype β] [DecidableEq β] {a : Matrix α β ℤ} {a' : Matrix β α ℤ} {δ : ℕ} (h : a' * a = δ • 1)
    {x : β → ℝ} {m : α → ℤ} (k : aux_sym_364 ℝ a *ᵥ x = fun i => (m i : ℝ)) : δ • x = fun i => ((a' *ᵥ m) i : ℝ) := by
  have o : aux_sym_364 ℝ (δ • (1 : Matrix β β ℤ)) = δ • (1 : Matrix β β ℝ) :=
    (map_nsmul (Int.castRingHom ℝ).mapMatrix δ 1).trans (congrArg (δ • ·) (map_one (Int.castRingHom ℝ).mapMatrix))
  rw [← aux_sym_6487, ← k, mulVec_mulVec, ← aux_sym_1428, h, o, smul_mulVec, one_mulVec]

theorem complex_eq_of_matrix_lem [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) (n : ℕ+) :
    (fun i => (((aux_sym_364 ℝ a *ᵥ fun i => (((m i / n : ℚ)) : ℝ)) i : ℝ) : ℂ)) = fun i => ((((a *ᵥ m) i / n : ℚ)) : ℂ) := by
  funext i
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

end

variable {K : aux_decl_563} {A B : AuxNs6036 K} {g g' : ℕ} {e : aux_sym_335 →+* ℂ}

def ad (P : AuxStruct92 A) : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A) := Additive.ofMul P

def auxDef_1715 (f : A.toGrp ⟶ B.toGrp) : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A) →+ SchemeGaloisNs.AuxStruct92 (aux_sym_7835 B) :=
  AddMonoidHom.mk' (fun P => ad (A := B) (P.hom ≫ f.hom.hom)) fun P Q => eq_of_scheme_lem_3 f P.hom Q.hom

theorem aux_lem_8498 (f : A.toGrp ⟶ B.toGrp) : auxDef_9168 (auxDef_1715 f) :=
  ⟨Limits.pullback.fst _ _ ≫ f.hom.hom.left, ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (CategoryTheory.Over.w f.hom.hom))).trans Limits.pullback.condition, fun P s h _ => by
      rw [← Category.assoc, h]
      rfl⟩

theorem aux_eq_lem_16486 (f : A.toGrp ⟶ B.toGrp) (s : SchemeGaloisNs.AuxNs181 K) (P : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A)) :
    auxDef_1715 f (s • P) = s • auxDef_1715 f P :=
  Category.assoc (SchemeGaloisNs.schemeRingHomDef_32 _ (SchemeGaloisNs.ring_hom_alg_hom_eq_lem_40 s)) P.hom f.hom.hom

theorem inj : Function.Injective (SchemeGaloisNs.aux_sym_3628.map (aux_sym_7835 A) e rfl : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A) →+ _) :=
  AuxNs372.injective_of_ring_hom_lem_3 (aux_sym_4240.aux_sym_7528.aux_sym_3836 (aux_sym_7835 A)) e rfl

variable {Φ : aux_sym_2504 A g} {Φ' : aux_sym_2504 B g'} {F : AuxNs4899 (aux_sym_7835 A) e g} {F' : AuxNs4899 (aux_sym_7835 B) e g'}
  {φ ψ : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A) →+ SchemeGaloisNs.AuxStruct92 (aux_sym_7835 B)} {a : Matrix (AuxNs257 g') (AuxNs257 g) ℤ}

variable (Φ Φ' φ a) in
def auxDef_63 : Prop := ∀ n p, φ (ad (Φ.t n (ofAdd p))) = ad (Φ'.t n (ofAdd (aux_sym_364 (ZMod n) a *ᵥ p)))

theorem aux_lem_23477 (h : aux_sym_2331 F F' φ a)
    (t : ∀ (n : ℕ+) (m : AuxNs257 g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom)
    (t' : ∀ (n : ℕ+) (m : AuxNs257 g' → ℤ), Φ'.t n (ofAdd fun i => (m i : ZMod n)) = (F'.torsion fun i => m i / n).hom) :
    auxDef_63 Φ Φ' φ a := fun n p => by
  choose m hm using fun i => ZMod.intCast_surjective (p i)
  obtain rfl : (fun i => (m i : ZMod n)) = p := funext hm
  have k : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n := inj (e := e) (by
    rw [h _ (fun i => ((m i / n : ℚ) : ℝ)) ((F.map_torsion _).trans (by simp only [Complex.ofReal_ratCast])),
      F'.map_torsion, complex_eq_of_matrix_lem])
  exact (congrArg (fun P => φ (ad P)) (t n m)).trans (k.trans (congrArg ad ((congrArg (fun q => Φ'.t n (ofAdd q))
    (aux_sym_6487 (ZMod n) a m)).trans (t' n _))).symm)

theorem aux_decl_3 (Φ : aux_sym_2504 A g) (s : AuxNs181 K) (n : ℕ+) (p) :
    aux_sym_7594 s • ad (Φ.t n (ofAdd p)) = ad (Φ.t n (ofAdd (aux_sym_3555 n (Φ.L.ρ s) *ᵥ p))) := Φ.law s n p

theorem aux_eq_lem_229 (h : auxDef_63 Φ Φ' φ a) (s : AuxNs181 K) (k : ∀ P, φ (aux_sym_7594 s • P) = aux_sym_7594 s • φ P) :
    aux_sym_364 aux_sym_6885 a * Φ.L.ρ s = Φ'.L.ρ s * aux_sym_364 aux_sym_6885 a := aux_eq_lem_15306 fun n p => by
  have := k (ad (Φ.t n (ofAdd p)))
  rw [aux_decl_3, h, h, aux_decl_3] at this
  have : aux_sym_364 (ZMod n) a *ᵥ aux_sym_3555 n (Φ.L.ρ s) *ᵥ p = aux_sym_3555 n (Φ'.L.ρ s) *ᵥ aux_sym_364 (ZMod n) a *ᵥ p := (Φ'.aux_sym_6437 n).1 this
  rw [aux_eq_lem_5339, aux_eq_lem_5339, zmod_eq_of_matrix_lem_7, ← mulVec_mulVec, ← mulVec_mulVec, this]

theorem aux_eq_lem_16252 (Φ : aux_sym_2504 A g) (h : auxDef_9168 φ) (k : auxDef_9168 ψ)
    (z : ∀ n p, φ (ad (Φ.t n (ofAdd p))) = ψ (ad (Φ.t n (ofAdd p)))) : φ = ψ :=
  AuxNs4304.aux_eq_lem_2649 h k fun P t => by
    obtain ⟨n, n₀, hn⟩ := t.exists_nsmul_eq_zero
    obtain ⟨p, hp⟩ := ((Φ.aux_sym_6437 ⟨n, n₀⟩).2 P).2 hn
    have := z ⟨n, n₀⟩ p.toAdd
    rw [ofAdd_toAdd, hp] at this
    exact this

theorem aux_lem_71 (p : auxDef_9168 φ) (h : auxDef_63 Φ Φ' φ a) (c : ∀ s, aux_sym_364 aux_sym_6885 a * Φ.L.ρ s = Φ'.L.ρ s * aux_sym_364 aux_sym_6885 a)
    (s : SchemeGaloisNs.AuxNs181 K) (P : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A)) : φ (s • P) = s • φ P := by
  obtain ⟨s, rfl⟩ : ∃ s', aux_sym_7594 s' = s := ⟨{ s.1 with commutes' := fun z => s.2 z z.2 }, rfl⟩
  have := aux_eq_lem_16252 Φ (AuxNs372.aux_sym_6446.aux_lem_33048 p (aux_sym_7594 s)⁻¹) p fun n q => by
    change (aux_sym_7594 s)⁻¹ • φ ((aux_sym_7594 s)⁻¹⁻¹ • _) = φ _
    rw [inv_inv, inv_smul_eq_iff, aux_decl_3, h, h, aux_decl_3, mulVec_mulVec, mulVec_mulVec, ← zmod_eq_of_matrix_lem_7, ← aux_eq_lem_5339, ← aux_eq_lem_5339, c]
  have : (aux_sym_7594 s)⁻¹ • φ ((aux_sym_7594 s)⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
  rw [← this, inv_inv, smul_inv_smul]

theorem aux_lem_26534 (h : aux_sym_2331 F F' φ a) {δ : ℕ} (i : AuxNs2553 a δ) {P : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A)} (z : φ P = 0) : δ • P = 0 := by
  obtain ⟨-, a', ha⟩ := i
  obtain ⟨w, hw⟩ := F.exp_fld_19.surj (SchemeGaloisNs.aux_sym_3628.map (aux_sym_7835 A) e rfl P)
  obtain ⟨x, rfl⟩ := F.fld_501.2.2 w
  have k := h P x hw.symm
  rw [z, map_zero] at k
  obtain ⟨m, hm⟩ := (F'.kernel _).1 k.symm
  have hx : aux_sym_364 ℝ a *ᵥ x = fun i => (m i : ℝ) := F'.fld_501.2.1 (hm.trans (by simp only [Complex.ofReal_intCast]))
  refine inj (e := e) ?_
  rw [map_nsmul, ← hw, ← map_nsmul, map_zero]
  refine (F.kernel _).2 ⟨a' *ᵥ m, ?_⟩
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext l
  have := congrArg Complex.ofReal (congrFun (aux_eq_lem_17 ha hx) l)
  simpa only [Pi.smul_apply, nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_intCast] using this

end aux_sym_9716.P.AuxNs5748

open aux_sym_9716.P.AuxNs5748 CategoryTheory in
theorem aux_sym_9716.P.aux_sym_4514 (_ : aux_sym_9716.aux_sym_655) (lin : aux_sym_9716.aux_sym_556) : aux_sym_9716.auxDef_9780 := by
  intro K _ A B e g g' Φ Φ' ⟨F, j, _, t⟩ ⟨F', j', _, t'⟩
  have := A.proper
  have := A.integral
  have := B.proper
  have := B.integral
  obtain ⟨l₁, l₂⟩ := lin K A B e g g' F F'
  refine ⟨fun f => ?_, fun a ha => ?_, fun f f' a h h' => ?_, aux_eq_lem_12612 AuxNs4536.aux_sym_335⟩
  · obtain ⟨a, c, r⟩ := l₂ _ (aux_lem_8498 f)
    have m := aux_lem_23477 r t t'
    refine ⟨a, ⟨by rw [j, j']; exact c, fun s _ => aux_eq_lem_229 m s (aux_eq_lem_16486 f _)⟩, m, fun δ i P hP => ?_⟩
    exact aux_lem_26534 r i (P := ad P) hP
  · obtain ⟨φ, p, r⟩ := l₁ a (by rw [← j, ← j']; exact ha.1)
    have m := aux_lem_23477 r t t'
    obtain ⟨f, hf⟩ := AuxNs372.aux_sym_7606.aux_eq_lem_6249 (A := aux_sym_4240.aux_sym_7528.aux_sym_3836 (aux_sym_7835 A)) (B := aux_sym_4240.aux_sym_7528.aux_sym_3836 (aux_sym_7835 B)) (φ := φ)
      ⟨p, aux_lem_71 p m fun s => ha.2 s trivial⟩
    obtain ⟨u, hu⟩ := aux_lem_83 AuxNs4536.aux_sym_335 (G := A.toGrp) (H := B.toGrp) f fun P Q =>
      (hf (ad P + ad Q : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A))).symm.trans ((congrArg SchemeGaloisNs.aux_sym_3628.hom (φ.map_add (ad P) (ad Q))).trans
        (congrArg₂ (fun x y : SchemeGaloisNs.AuxStruct92 (aux_sym_7835 B) => (x + y).hom) (hf (ad P)) (hf (ad Q))))
    refine ⟨u, fun n q => ?_⟩
    rw [hu]
    exact (hf (ad _)).symm.trans (m n q)
  · have := aux_eq_lem_16252 Φ (aux_lem_8498 f) (aux_lem_8498 f') fun n q => (h n q).trans (h' n q).symm
    exact eq_of_scheme_lem_15 (AuxNs372.aux_sym_7606.aux_eq_lem_244 (A := aux_sym_4240.aux_sym_7528.aux_sym_3836 (aux_sym_7835 A)) (B := aux_sym_4240.aux_sym_7528.aux_sym_3836 (aux_sym_7835 B)) fun P => DFunLike.congr_fun this P)
