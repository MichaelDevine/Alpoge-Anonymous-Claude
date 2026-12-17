import Proofs.Derivation.DerivationMatrixDet50
import Proofs.Polynomial.PolyMatrixDetEq56
import Proofs.Matrix.MatrixDetSubmoduleEq54
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation92
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.aux_sym_9049
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_10933 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.aux_sym_4504.K Filter
open aux_sym_6671.aux_sym_4504.A hiding aux_sym_6537
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
variable {D : AuxStruct54} {C : D.AuxNs171} {n p d : ℕ} {α : aux_sym_5046 D.n ℚ}

theorem aux_sym_111 {A B : aux_sym_5046 n ℚ} (h : ∀ a, B *ᵥ a = 0 → A *ᵥ a = 0) : ∃ X, A = X * B := by
  obtain ⟨s, hs⟩ := B.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective B.mulVecLin.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  refine ⟨A * LinearMap.toMatrix' g, mulVec_injective (funext fun v => ?_)⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← sub_eq_zero, ← mulVec_sub]
  refine h _ ?_
  rw [mulVec_sub, sub_eq_zero]
  exact ((congrArg (B *ᵥ ·) (LinearMap.congr_fun hg ⟨_, v, rfl⟩)).trans (congrArg Subtype.val (LinearMap.congr_fun hs ⟨_, v, rfl⟩))).symm
theorem aux_sym_9628 {R : Type} [CommRing R] (φ : ℚ →+* R) {X θ : aux_sym_5046 n ℚ} (h : θ ∈ Algebra.adjoin ℚ {X}) {M : aux_sym_5046 n R}
    (c : Commute M (φ.mapMatrix X)) : Commute M (φ.mapMatrix θ) := by
  induction h using Algebra.adjoin_induction with
  | mem _ h => exact h ▸ c
  | algebraMap q => exact (show φ.mapMatrix (algebraMap ℚ (aux_sym_5046 n ℚ) q) = scalar (Fin n) (φ q) from diagonal_map (map_zero φ)) ▸
      (scalar_commute _ (Commute.all _) M).symm
  | add _ _ _ _ a b => rw [map_add]; exact a.add_right b
  | mul _ _ _ _ a b => rw [map_mul]; exact a.mul_right b
theorem aux_lem_9974 (h : aux_sym_10430 D D d α) (m : ℕ) : aux_sym_10430 D D (d ^ m) (α ^ m) := by
  induction m with
  | zero => simpa using aux_lem_5485
  | succ m ih => rw [pow_succ, pow_succ]; exact aux_lem_5129 ih h
theorem aux_sym_1498 {s : AuxStruct242} {E : aux_sym_2504 s D} {y} : AuxNs30 s E 0 y ↔ y ∈ D.X ∧ AuxNs6498.Frame s.s y E := by
  rw [AuxNs30, neg_zero, show ex s.H (0 : aux_sym_3583 s.s.N ℂ) = 1 by simp [ex, L.aux_eq_zero_lem_1359], Matrix.one_mul]
section
variable [Fact p.Prime] {e : aux_sym_6649 D C p} {P : aux_sym_3628 e} {b : aux_sym_5046 e.s.N e.K} {γ : aux_sym_5046 D.n (aux_sym_1633 p)}
theorem of_complex_lem_815 {c x k} (u : aux_sym_6738 P c x k) (g : aux_sym_5046 e.s.N ℂ) : aux_sym_6738 (⟨P.y, P.a, g * P.E⟩ : aux_sym_3628 e) c x (g * k) :=
  let ⟨_, _, _, ⟨d, c, α, w, a, b, f⟩, k, o⟩ := aux_mem_lem_1410 u
  aux_sym_4421 u.1 ⟨d, c, α, w, a, b, by rw [← f]; simp only [Matrix.mul_assoc]⟩ k o
theorem aux_lem_2307 (E : aux_sym_2532 e) (h : AuxStruct50 P b γ) : aux_sym_10258 P 1 ∧ aux_sym_8586 3 1 P P.y P.E := by
  obtain ⟨a, ⟨h, m, -, f, -, c, x, u, -⟩, -⟩ := h
  obtain ⟨j, aux_sym_7167, rfl⟩ := E.aux_sym_10449.1 m
  exact ⟨⟨isUnit_one, c, _, j.map e.ι, (of_ring_hom_lem_48 (E.aux_decl_416 (.id _) aux_sym_7167).1 _).1, fun i k l => Subtype.ext (congrArg Subtype.val (f i k l) :),
    by rwa [one_mul]⟩, aux_mem_lem_2615, 1, aux_mem_lem_2615, by rw [one_mul, ← a]; exact aux_lem_10780⟩
end
variable (ty : aux_sym_1345) (nat : auxDef_9725) (aux_sym_7426 : AuxNs2885) (fb : aux_sym_10213) (aux_sym_1524 : aux_sym_5566.auxDef_11238) (aux_sym_7314 : auxDef_6781) (red : aux_sym_4504.auxDef_12687)

include ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red in
theorem aux_sym_1924 (aux_sym_2858 : primeCoprimeDef_6) (aux_sym_9570 : auxDef_4023) (rat : auxDef_4220) (pos : auxDef_2938) : complexDef_124 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := aux_sym_6527 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red D C g s
  obtain ⟨c, cp, h2⟩ := aux_sym_9570 D C g s
  obtain ⟨aux_sym_10146, -, h3⟩ := rat D C g s
  obtain ⟨aux_sym_10046, -, h4⟩ := pos D C g s
  refine ⟨c1 + c + aux_sym_10146 + aux_sym_10046, by omega, fun p _ e q l P b γ η j t bs pp hd fx a => ?_⟩
  have E := h1 p e q (by omega)
  obtain ⟨-, r1, r2⟩ := h3 p e q (by omega) P b γ bs
  have f := ((h4 p e q (by omega)).2.2 P 1 (aux_lem_2307 E bs).1).1 _ _ _ _ (aux_lem_2307 E bs).2
  rw [inv_one, Matrix.one_mul, aux_sym_1498] at f
  obtain ⟨θ, N, cN, hk, adj, ker⟩ := aux_sym_2858 D p aux_decl_168 P.y f.1 t hd
  have gi := aux_eq_lem_15127 (p := p) θ c ▸ ((h2 p e q (by omega)).2 _ (aux_mem_lem_2260 hk)).2
  replace hk := aux_lem_9974 hk c
  replace adj := pow_mem adj c
  obtain ⟨X, hX⟩ := aux_sym_111 (A := θ ^ c - 1) fun a h => by rw [sub_mulVec, (ker c cp a).2 h, one_mulVec, sub_self]
  obtain ⟨Y, hY⟩ := aux_sym_111 (B := θ ^ c - 1) fun a h => (ker c cp a).1 (by rwa [sub_mulVec, one_mulVec, sub_eq_zero] at h)
  generalize θ ^ c = θ at *
  have ty : aux_sym_79 θ P.y = P.y := by
    have := congrArg ((Rat.castHom ℝ).mapMatrix · *ᵥ P.y) hX
    rwa [map_mul, map_sub, map_one, sub_mulVec, one_mulVec, ← mulVec_mulVec, show (Rat.castHom ℝ).mapMatrix (ad D.L ℚ (aux_sym_7755 t)) = _ from
      (L.aux_eq_lem_11692 _).symm, L.aux_eq_lem_10312, show ad D.L ℝ P.y *ᵥ _ = 0 from hd, neg_zero, mulVec_zero, sub_eq_zero] at this
  have ac : (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (aux_sym_7755 t)) = ad D.L ℂ fun i => (t i : ℂ) :=
    (B.aux_eq_lem_10227 _ _).trans (congrArg _ (funext fun _ => Rat.cast_intCast _))
  obtain ⟨S, s1, s2, -⟩ := B.aux_sym_4787 (L.det_ne_zero_lem_7 D.mem) e.hH.1.aux_sym_9261 f.2.1 (e.hH.2.1 ▸ f.2.2.1)
  have aux_sym_7098 : S * P.E * aux_decl_38 θ = aux_decl_38 θ * (S * P.E) := aux_sym_9628 (Rat.castHom ℂ) adj (by
    rw [ac, Commute, SemiconjBy, ← Matrix.mul_assoc, s2, Matrix.mul_assoc, Matrix.mul_assoc, f.2.2.1, e.hH.2.1])
  replace hX := congrArg (Rat.castHom ℂ).mapMatrix hX
  replace hY := congrArg (Rat.castHom ℂ).mapMatrix hY
  rw [map_mul, map_sub, map_one, ac] at hX hY
  change _ = _ * (aux_decl_38 θ - 1) at hY
  have key : ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔ (P.E * aux_decl_38 θ * S) *ᵥ a = a := fun a => ⟨fun h => by
    rw [show aux_decl_38 θ = _ from eq_add_of_sub_eq hX, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, s1, Matrix.mul_assoc, Matrix.mul_assoc, s2]
    simp only [add_mulVec, ← mulVec_mulVec, h, mulVec_zero, zero_add, one_mulVec], fun h => by
    have : aux_decl_38 θ *ᵥ S *ᵥ a = S *ᵥ a := by
      conv_rhs => rw [← h, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_7098, Matrix.mul_assoc, Matrix.mul_assoc, s1,
        Matrix.mul_one, ← mulVec_mulVec]
    rw [← Matrix.one_mul (ad _ _ _), ← s1, Matrix.mul_assoc, ← s2, hY]
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec]
    rw [this, sub_self, mulVec_zero, mulVec_zero]⟩
  obtain ⟨h, -, hu, -, -, c₀, x, u, -⟩ := bs.2.1
  have q : aux_sym_4504.Eq (⟨P.y, P.a, P.E * aux_decl_38 θ * S * P.E⟩ : aux_sym_3628 e) (P.aux_decl_212 (aux_sym_4055 p θ)) := ⟨_, cN.pow_left c, θ, hk, ty.symm, by
    change P.a * _ = _ * P.a
    rw [bs.1, mul_one, one_mul], by
    change P.E * _ = P.E * aux_decl_38 θ * S * P.E
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← aux_sym_7098, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s1, Matrix.one_mul]⟩
  obtain ⟨j', st⟩ := r2 _ gi (let ⟨_, _, _, w, k, o⟩ := aux_mem_lem_1410 u
    aux_sym_4429 (aux_lem_19898 (Q := ⟨P.y, P.a, P.E * aux_decl_38 θ * S * P.E⟩) (aux_lem_21268 w) (aux_lem_21268 w :) k (aux_sym_7579.aux_sym_169 (aux_lem_8419 o))) q)
  have z := E.aux_sym_5103 st.2.2 (aux_sym_4737 (of_complex_lem_815 u _) q) (aux_sym_10933.aux_lem_12270 u j') (.aux_sym_169 E.v (E.K ⊤) (aux_decl_7 u.1) _)
  rw [map_one, mul_one] at z
  have cm : aux_sym_3549 e j * aux_sym_3549 e j' = aux_sym_3549 e j' * aux_sym_3549 e j := by
    rw [← map_mul, ← map_mul, ((r1 _ _ ((r1 η j pp.1).1 _ _ st).1).1 _ _ ((r1 _ _ st).1 _ _ pp.1).1).2.1 (aux_sym_9628 (aux_sym_7115 p) adj (by
      have := ((h2 p e ‹_› (by omega)).2 _ (aux_mem_lem_378 pp.1.1)).1.2 (aux_sym_10311 p (aux_sym_7755 t))
      rwa [fx, show ad D.L (aux_sym_1633 p) (aux_sym_10311 p (aux_sym_7755 t)) = _ from (B.aux_eq_lem_10227 (aux_sym_7115 p) _).symm] at this))]
  rw [key, key, (hu.map (aux_sym_3549 e)).mul_right_cancel z, mulVec_mulVec, show _ * e.C j = _ from cm.symm, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.2 ((E.aux_decl_416 e.W.subtype pp.1.2.1).1.1.1.map (aux_sym_3549 e))).eq_iff.symm

open TensorProduct in
theorem fin {R : Type} [CommRing R] (S : Subring R) (h : S.subtype.Etale) (x₀ : R →+* ℂ) : {x : R →+* ℂ | ∀ s ∈ S, x s = x₀ s}.Finite := by
  letI := (x₀.comp S.subtype).toAlgebra
  have : Algebra.Etale S R := RingHom.etale_algebraMap.1 h
  have := Algebra.FormallyUnramified.finite_of_free ℂ (ℂ ⊗[S] R)
  exact Finite.of_injective (fun x => Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (⟨x.1, fun s => x.2 s s.2⟩ : R →ₐ[S] ℂ) fun _ _ => .all _ _)
    fun x y e => Subtype.ext (RingHom.ext fun r => by
      have := DFunLike.congr_fun e (1 ⊗ₜ r)
      simp only [Algebra.TensorProduct.lift_tmul, map_one, one_mul] at this
      exact this)
open MvPolynomial NumberField in
theorem gen (fib : Top.auxDef_11671) {s K N} (g : AuxNs6498.DerivationMatrixDetStruct C s K N) [FiniteDimensional ℚ K] {ζ : ℂ} (z : IsAlgebraic ℚ ζ) :
    ∃ (n c : ℕ) (r : Fin n → g.R), (∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S) ∧ ∀ x y E k η, g.aux_sym_7508 x y E → C.AuxStruct101 k y →
      C.AuxNs211 k y η → ∃ k' : H.AuxStruct297, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧
        ∀ i : Option _, i.elim ζ (x ∘ r) ∈ k' ∧ aux_sym_7169 (c * (η + 1)) (i.elim ζ (x ∘ r)) := by
  have : NumberField K := {}
  obtain ⟨n, φ, hφ⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ℤ) (S := g.R)).1 (RingHom.finiteType_algebraMap.1
    (RingHom.ext_int _ (algebraMap ℤ g.R) ▸ (RingHom.FiniteType.of_finitePresentation g.aux_sym_4369.finitePresentation).comp
      ((RingHom.finiteType_algebraMap (A := 𝓞 K).2 inferInstance).comp (RingHom.finiteType_algebraMap (A := ℤ).2 inferInstance))))
  have aux_sym_10007 : ∀ S : Subring g.R, (∀ i, φ (X i) ∈ S) → ∀ a, a ∈ S := fun S h a => by
    obtain ⟨a, rfl⟩ := hφ a
    induction a using MvPolynomial.induction_on with
    | C a => simp
    | add _ _ a b => exact map_add φ _ _ ▸ add_mem a b
    | mul_X _ i a => exact map_mul φ _ _ ▸ mul_mem a (h i)
  obtain ⟨r, aux_sym_10007⟩ : ∃ r : Fin n → g.R, ∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S := ⟨_, aux_sym_10007⟩
  let ι : 𝓞 K →+* ℂ := K.val.toRingHom.comp (algebraMap _ K)
  obtain ⟨c, h⟩ := fib _ _ {F | (∀ μ, IsAlgebraic ℚ (F.coeff μ)) ∧ ∀ x : g.R →+* ℂ, x.comp g.o = ι →
      eval (Sum.elim (x ∘ g.f) fun i : Option _ => i.elim ζ (x ∘ r)) F = 0} (fun _ h => h.1) fun p => by
    have aux_sym_3958 : ∀ q, (∀ F : MvPolynomial _ ℂ, (∀ μ, IsAlgebraic ℚ (F.coeff μ)) ∧ (∀ x : g.R →+* ℂ, x.comp g.o = ι →
        eval (Sum.elim (x ∘ g.f) fun i : Option _ => i.elim ζ (x ∘ r)) F = 0) → eval (Sum.elim p q) F = 0) →
        ∃ x : g.R →+* ℂ, (x.comp g.o = ι ∧ x ∘ g.f = p) ∧ (fun i : Option _ => i.elim ζ (x ∘ r)) = q := fun q h => by
      have ev : ∀ p q P, eval (Sum.elim p q) (map ι (rename (Sum.map id some) P)) =
          eval₂Hom ι (Sum.elim p (q ∘ some) : Fin (C.r 3) ⊕ Fin n → ℂ) P := fun p q P => by
        rw [eval_map, eval₂_rename, Sum.elim_comp_map]; rfl
      obtain ⟨x, hx⟩ := MvpolyMatrixNs36.aux_sym_111 (eval₂Hom g.o (Sum.elim g.f r)) (aux_sym_10007 (RingHom.range _) fun i => ⟨X (.inr i), eval₂Hom_X' _ _ _⟩)
        (eval₂Hom ι (Sum.elim p (q ∘ some))) fun P e => ev p q P ▸ h _ ⟨fun μ => coeff_map ι _ μ ▸
          (Algebra.IsAlgebraic.isAlgebraic _).algHom K.val, fun x u => by
            have := congrArg x e
            rw [map_eval₂Hom, u, map_zero, show (fun i => x (Sum.elim g.f r i)) = _ from Sum.comp_elim x g.f r] at this
            exact (ev _ _ P).trans this⟩
      refine ⟨x, ⟨RingHom.ext fun a => by simpa using hx (.C a), funext fun i => by simpa using hx (X (.inl i))⟩, funext fun i => ?_⟩
      cases i with
      | some i => simpa using hx (X (.inr i))
      | none =>
        have := h (map (algebraicClosure ℚ ℂ).val.toRingHom (.C ⟨ζ, mem_algebraicClosure_iff.2 z⟩ - X (.inr none)))
          ⟨fun μ => by rw [coeff_map]; exact mem_algebraicClosure_iff.1 (Subtype.property _), fun x _ => by simp⟩
        simpa [sub_eq_zero] using this
    refine (Set.Finite.subset (Set.Finite.image _ (?_ : {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}.Finite)) aux_sym_3958).countable
    obtain e | ⟨x₀, a, b⟩ := Set.eq_empty_or_nonempty {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}
    · exact Set.finite_empty.subset e.le
    obtain ⟨u, u1, aux_sym_8753⟩ := g.eta
    refine (fin _ aux_sym_8753 x₀).subset fun x m => ?_
    have l : Set.range g.o ∪ Set.range g.f ⊆ x.eqLocus x₀ := Set.union_subset (Set.range_subset_iff.2
      (DFunLike.congr_fun (m.1.trans a.symm))) (Set.range_subset_iff.2 (congrFun (m.2.trans b.symm)))
    exact Subring.closure_le (t := x.eqLocus x₀).2 (Set.insert_subset ((map_units_inv x u).trans
      ((congrArg _ (Subring.closure_le.2 l u1)).trans (map_units_inv x₀ u).symm)) l)
  refine ⟨n, c, r, aux_sym_10007, fun x y E k η o i ⟨aux_sym_5940, s, s0, hs⟩ => ?_⟩
  obtain ⟨m, -, f, -⟩ := g.fr x y E o
  obtain ⟨k', s', a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := h (x ∘ g.f) _ k (s * C.θ 3 y g.i) η (fun F h => h.2 x (RingHom.ext ((g.all x).1 ⟨y, E, o⟩))) i.2.1
    (mul_ne_zero s0 fun e => (C.base 3 three_pos dvd_rfl).1.model.ne y m (funext fun j => by rw [← f, e, mul_zero]; rfl)) aux_sym_5940
    (Option.forall.2 ⟨by simpa using hs _, fun j => by
      rw [show s * C.θ 3 y g.i * (some j).elim 1 (x ∘ g.f) = s * C.θ 3 y j from (mul_assoc _ _ _).trans
        (congrArg _ ((mul_comm _ _).trans (f j)))]
      exact hs j⟩)
  have b := aux_sym_6135 none
  rw [Option.elim_none, mul_one] at b
  exact ⟨k', a1, a2, a3, fun j => ⟨inv_mul_cancel_left₀ aux_sym_6438 (j.elim ζ (x ∘ r)) ▸ mul_mem (inv_mem b.1) (aux_sym_6135 (some j)).1, s', aux_sym_6438, b.2,
    (aux_sym_6135 (some j)).2⟩⟩

end aux_sym_6671.aux_sym_5162.aux_sym_9049
