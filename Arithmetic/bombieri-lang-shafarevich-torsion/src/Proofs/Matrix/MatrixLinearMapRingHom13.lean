import Proofs.NumberField.NumberFieldMvpolyMatrixDefs5
import Proofs.NumberField.NumberFieldPolyMatrixNeZero3
import Proofs.MvPolynomial.MvpolyMatrixRingHom20
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P.AuxNs292
open AuxNs1944 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module

section
variable {n n' : Type} [Fintype n] [DecidableEq n]
def aux_sym_1168 (n : Type) : aux_sym_9092 n →ₗ[ℚ] V n := (AddMonoidHom.mk' (aux_sym_152 : aux_sym_9092 n → V n) fun a b =>
  Prod.ext (funext fun i => Rat.cast_add (a.1 i) (b.1 i)) (funext fun i => Rat.cast_add (a.2 i) (b.2 i))).toRatLinearMap
theorem aux_sym_1584 (i k : n) : (((Pi.single i 1 : n → ℚ) k : ℚ) : ℝ) = (Pi.single i 1 : n → ℝ) k := by
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs
  exacts [Rat.cast_one, Rat.cast_zero]
theorem hb (i : n ⊕ n) : aux_sym_152 (((Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)) i) = ((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)) i := by
  rw [Basis.prod_apply, Basis.prod_apply]
  rcases i with i | i
  · simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, Pi.basisFun_apply]
    exact Prod.ext (funext (aux_sym_1584 i)) (funext fun _ => Rat.cast_zero)
  · simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, Pi.basisFun_apply]
    exact Prod.ext (funext fun _ => Rat.cast_zero) (funext (aux_sym_1584 i))
theorem den {M : Type} [AddCommGroup M] [Module ℝ M] (L L' : V n →ₗ[ℝ] M) (h : ∀ a, L (aux_sym_152 a) = L' (aux_sym_152 a)) (v : V n) : L v = L' v :=
  LinearMap.congr_fun (((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)).ext fun i => by rw [← hb, h]) v
theorem linear_map_eq_lem_30 (f : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n') : ∃ L : V n →ₗ[ℝ] V n', ∀ a, L (aux_sym_152 a) = aux_sym_152 (f a) := by
  obtain ⟨L, hL⟩ : ∃ L : V n →ₗ[ℝ] V n', ∀ i, L (((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)) i) = aux_sym_152 (f (((Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)) i)) :=
    ⟨((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)).constr ℝ _, Basis.constr_basis _ ℝ _⟩
  exact ⟨L, fun a => LinearMap.congr_fun (f := L.restrictScalars ℚ ∘ₗ aux_sym_1168 n) (g := aux_sym_1168 n' ∘ₗ f)
    (((Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)).ext fun i => (congrArg L (hb i)).trans (hL i)) a⟩
theorem aux_sym_68 {Ω : Matrix n n ℂ} (h : aux_sym_4990 Ω) : ∃ P : V n ≃ₗ[ℝ] (n → ℂ), ∀ a, aux_sym_5201 Ω a = P a :=
  h.aux_lem_29120.elim fun P e => ⟨P.toLinearEquiv, fun a => (congrFun e a).symm⟩
theorem aux_sym_1952 {Ω : Matrix n n ℂ} (h : aux_sym_4990 Ω) {N N' : Matrix n' n ℂ} (e : ∀ a, N *ᵥ aux_sym_5201 Ω (aux_sym_152 a) = N' *ᵥ aux_sym_5201 Ω (aux_sym_152 a)) (z : n → ℂ) : N *ᵥ z = N' *ᵥ z := by
  obtain ⟨P, hP⟩ := aux_sym_68 h
  obtain ⟨v, rfl⟩ := P.surjective z
  simp only [hP] at e
  exact den (N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) (N'.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) e v
end

variable {g h : ℕ}
theorem aux_decl_292 {a : aux_sym_9092 (Fin g)} : aux_sym_152 a ∈ aux_sym_5109 g ↔ a ∈ AuxStruct291 (Fin g) := aux_sym_4814.aux_sym_9014.trans AuxNs4764.aux_iff_lem_1106.symm
theorem aux_lem_127 {b : V (Fin g)} (m : b ∈ aux_sym_5109 g) : ∃ a, aux_sym_152 a = b := by
  obtain ⟨l, rfl⟩ := aux_sym_4814.aux_sym_9014.1 m
  exact ⟨(fun i => l.1 i, fun i => l.2 i), Prod.ext (funext fun i => Rat.cast_intCast _) (funext fun i => Rat.cast_intCast _)⟩
theorem aux_sym_706 {r : ℚ} (m : ∀ q : ℚ, q * r ∈ AddSubgroup.zmultiples (1 : ℚ)) : r = 0 := by
  by_contra n
  obtain ⟨k, e⟩ := AddSubgroup.mem_zmultiples_iff.1 (m (2⁻¹ * r⁻¹))
  rw [mul_assoc, inv_mul_cancel₀ n, zsmul_one, mul_one] at e
  have : (2 * k : ℤ) = 1 := by
    have e' : ((2 * k : ℤ) : ℚ) = (1 : ℤ) := by push_cast; rw [e]; norm_num
    exact Int.cast_injective e'
  omega
theorem aux_sym_4923 {a : aux_sym_9092 (Fin g)} (m : ∀ q : ℚ, q • a ∈ AuxStruct291 (Fin g)) : a = 0 :=
  Prod.ext (funext fun i => aux_sym_706 fun q => (m q).1 i trivial) (funext fun i => aux_sym_706 fun q => (m q).2 i trivial)

variable {G T : Type} [AddCommGroup G] [AddCommGroup T] {Λ : AddSubgroup (Fin g → ℂ)} (u : AddSubgroup ((Fin g → ℂ) × G))
  (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (ρ : T →+ V (Fin h) ⧸ aux_sym_5109 h)
def aux_sym_3254 (N : Matrix (Fin h) (Fin g) ℂ) (f : G → T) : Prop := ∀ z p (b : V (Fin h)), (z, p) ∈ u → aux_sym_5201 W b = N *ᵥ z → ρ (f p) = b
variable {u Ω W ρ} {e : Q →+* ℂ} {x : T → aux_sym_6119 (Fin h) 4 → Q} {τ : aux_sym_9092 (Fin h) →+ T} {π : aux_sym_9092 (Fin g) →+ G} {ψ : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin h)} {N : Matrix (Fin h) (Fin g) ℂ}

theorem aux_sym_62 (B : Base Λ u) {z : Fin g → ℂ} {p p' : G} (a : (z, p) ∈ u) (b : (z, p') ∈ u) : p = p' :=
  sub_eq_zero.1 (B.ker.2 _ (by rw [← sub_self z]; exact u.sub_mem a b))

theorem aux_sym_216 (aux_sym_1796 : auxDef_8021) (alg : auxDef_9491) (aux_sym_2096 : auxDef_9101) (B : Base Λ u) (s : aux_sym_4990 Ω) (s' : aux_sym_4990 W) (aux_sym_8060 : aux_sym_7939 e W x τ ρ) (hπ : ∀ a, (aux_sym_5201 Ω (aux_sym_152 a), π a) ∈ u)
    (hΛ : ∀ a, aux_sym_5201 Ω a ∈ Λ → a ∈ aux_sym_5109 g) {I : Type} [Fintype I] {y : G → I → Q} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ} (t0 : aux_sym_3548 Λ H ϑ)
    (t1 : ∀ z, ϑ z ≠ 0) (t2 : ∀ z p, (z, p) ∈ u → ∃ κ : ℂ, ϑ z = κ • (e ∘ y p)) (aux_sym_9222 : ∀ z w (κ : ℂ), ϑ z = κ • ϑ w → z - w ∈ Λ)
    (aux_sym_8421 : ∀ z (κ : ℂ) η, ϑ z = κ • (e ∘ η) → ∃ p, (z, p) ∈ u) (hN : ∀ a, aux_sym_5201 W (aux_sym_152 (ψ a)) = N *ᵥ aux_sym_5201 Ω (aux_sym_152 a)) (hk : ∀ a, π a = 0 → ψ a ∈ AuxStruct291 _) :
    ∃ F : G →+ T, aux_sym_3254 u W ρ N F ∧ aux_sym_8954 y (x ∘ F) := by
  obtain ⟨P, hP⟩ := aux_sym_68 s
  obtain ⟨P', hP'⟩ := aux_sym_68 s'
  have aux_sym_625 : ∀ z, ∃ b, aux_sym_5201 W b = z := fun z => ⟨P'.symm z, (hP' _).trans (P'.apply_symm_apply z)⟩
  have lt : ∀ l ∈ Λ, ∃ b ∈ aux_sym_5109 h, aux_sym_5201 W b = N *ᵥ l := fun l m => by
    obtain ⟨v, rfl⟩ := P.surjective l
    rw [← hP] at m ⊢
    obtain ⟨a, rfl⟩ := aux_lem_127 (hΛ v m)
    exact ⟨_, aux_decl_292.2 (hk a (aux_sym_62 B (hπ a) ((B.ker.1 _).2 m))), hN a⟩
  obtain ⟨H', h_step_43419, aux_sym_6612, -, r1⟩ := aux_sym_1796 g h Λ W N s' lt
  have nz : ∀ z, h_step_43419 z ≠ 0 := fun z => by
    obtain ⟨b, hb⟩ := aux_sym_625 (N *ᵥ z)
    obtain ⟨κ, aux_sym_5270, aux_sym_5336⟩ := r1 z b hb
    rw [aux_sym_5336]
    exact smul_ne_zero aux_sym_5270 (s'.aux_ne_zero_lem_1108 (by decide) (by decide) b)
  have aux_sym_2124 : ∀ z b t, aux_sym_5201 W b = N *ᵥ z → ρ t = b → ∃ c : ℂ, h_step_43419 z = c • (e ∘ x t) := fun z b t hb a => by
    obtain ⟨κ, -, aux_sym_5336⟩ := r1 z b hb
    obtain ⟨c, hc⟩ := aux_sym_8060.val t b a
    exact ⟨κ * c, by rw [aux_sym_5336, hc, smul_smul]⟩
  have al := alg g G e Λ u B I _ H H' ϑ h_step_43419 y t0 aux_sym_6612 (fun z => ⟨t1 z, nz z⟩) t2 aux_sym_9222 fun z k aux_sym_5270 m => by
    obtain ⟨v, rfl⟩ := P.surjective z
    rw [← map_nsmul, ← hP] at m
    obtain ⟨a, ha⟩ := aux_lem_127 (hΛ _ m)
    have e1 : aux_sym_152 ((k : ℚ)⁻¹ • a) = v := ((aux_sym_1168 _).map_smul _ a).trans (by
      show (k : ℚ)⁻¹ • aux_sym_152 a = v
      rw [ha, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 aux_sym_5270)])
    rw [← hP, ← e1]
    exact (aux_sym_2124 _ _ _ (hN _) (aux_sym_8060.tor _)).imp fun c hc => ⟨_, hc⟩
  have ex : ∀ p, ∃ t, ∀ z (b : V (Fin h)), (z, p) ∈ u → aux_sym_5201 W b = N *ᵥ z → ρ t = b := fun p => by
    obtain ⟨z₀, m₀⟩ := B.aux_sym_1139 p
    obtain ⟨b₀, h₀⟩ := aux_sym_625 (N *ᵥ z₀)
    obtain ⟨κ, aux_sym_5270, aux_sym_5336⟩ := r1 z₀ b₀ h₀
    obtain ⟨c, η, hc⟩ := al z₀ p m₀
    obtain ⟨t, ht⟩ := aux_sym_8060.all b₀ (κ⁻¹ * c) η (by rw [← smul_smul, ← hc, aux_sym_5336, inv_smul_smul₀ aux_sym_5270])
    refine ⟨t, fun z b m hb => ht.trans (QuotientAddGroup.eq.2 ?_)⟩
    obtain ⟨b', m', e'⟩ := lt (z - z₀) ((B.ker.1 _).1 (by rw [← sub_self p]; exact u.sub_mem m m₀))
    rw [mulVec_sub, ← hb, ← h₀, hP', hP', hP', ← map_sub] at e'
    rwa [neg_add_eq_sub, ← P'.injective e']
  choose F hF using ex
  have ad : ∀ p q, F (p + q) = F p + F q := fun p q => aux_sym_8060.inj (by
    obtain ⟨z, m⟩ := B.aux_sym_1139 p
    obtain ⟨w, m'⟩ := B.aux_sym_1139 q
    obtain ⟨b, hb⟩ := aux_sym_625 (N *ᵥ z)
    obtain ⟨b', hb'⟩ := aux_sym_625 (N *ᵥ w)
    rw [map_add, hF p z b m hb, hF q w b' m' hb', hF (p + q) (z + w) (b + b') (u.add_mem m m') (by rw [mulVec_add, ← hb, ← hb', hP', hP', hP', map_add]),
      QuotientAddGroup.mk_add])
  refine ⟨AddMonoidHom.mk' F ad, fun z p b => hF p z b, aux_sym_2096 g G e Λ u B I _ H H' ϑ y _ t0 t1 t2 aux_sym_8421 ⟨h_step_43419, aux_sym_6612, nz, fun z p m => ?_⟩⟩
  obtain ⟨b, hb⟩ := aux_sym_625 (N *ᵥ z)
  exact aux_sym_2124 z b _ hb (hF p z b m hb)

theorem inj (B : Base Λ u) (s : aux_sym_4990 Ω) (s' : aux_sym_4990 W) (hπ : ∀ a, (aux_sym_5201 Ω (aux_sym_152 a), π a) ∈ u) (hΛ : ∀ a, aux_sym_5201 Ω a ∈ Λ → a ∈ aux_sym_5109 g)
    (hN : ∀ a, aux_sym_5201 W (aux_sym_152 (ψ a)) = N *ᵥ aux_sym_5201 Ω (aux_sym_152 a)) (hk : ∀ a, ψ a ∈ AuxStruct291 _ → π a = 0) {F : G →+ T} (hF : aux_sym_3254 u W ρ N F) : Function.Injective F := by
  obtain ⟨P, hP⟩ := aux_sym_68 s
  obtain ⟨P', hP'⟩ := aux_sym_68 s'
  obtain ⟨χ, hχ⟩ := ψ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a z => aux_sym_4923 fun q => aux_decl_292.1 (hΛ _ ((B.ker.1 _).1 (by
    rw [← hk (q • a) (by rw [map_smul, z, smul_zero]; exact zero_mem _)]
    exact hπ _))))
  obtain ⟨L, hL⟩ := linear_map_eq_lem_30 ψ
  obtain ⟨M, hM⟩ := linear_map_eq_lem_30 χ
  refine (injective_iff_map_eq_zero F).2 fun p z => ?_
  obtain ⟨w, m⟩ := B.aux_sym_1139 p
  obtain ⟨v, rfl⟩ := P.surjective w
  have e1 : aux_sym_5201 W (L v) = N *ᵥ P v := (hP' _).trans (den (P'.toLinearMap ∘ₗ L) (N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) (fun a => by
    show P' (L (aux_sym_152 a)) = N *ᵥ P (aux_sym_152 a)
    rw [hL, ← hP', hN, hP]) v)
  have e2 : M (L v) = v := den (M ∘ₗ L) LinearMap.id (fun a => by
    show M (L (aux_sym_152 a)) = aux_sym_152 a
    rw [hL, hM]
    exact congrArg aux_sym_152 (LinearMap.congr_fun hχ a)) v
  have aux_sym_7858 := hF _ p _ m e1
  rw [z, map_zero] at aux_sym_7858
  have aux_sym_755 := (QuotientAddGroup.eq_zero_iff _).1 aux_sym_7858.symm
  obtain ⟨a, ha⟩ := aux_lem_127 aux_sym_755
  rw [← ha, hM] at e2
  subst e2
  rw [hL] at aux_sym_755
  rw [← hP] at m
  exact (aux_sym_62 B m (hπ _)).trans (hk _ (aux_decl_292.1 aux_sym_755))

theorem aux_sym_105 (B : Base Λ u) (s : aux_sym_4990 Ω) (hπ : ∀ a, (aux_sym_5201 Ω (aux_sym_152 a), π a) ∈ u) (hΛ : ∀ a, aux_sym_5201 Ω a ∈ Λ → a ∈ aux_sym_5109 g) {M : Matrix (Fin g) (Fin g) ℂ}
    {a : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin g)} (h : ∀ b, (M *ᵥ aux_sym_5201 Ω (aux_sym_152 b), π (a b)) ∈ u) (b : aux_sym_9092 (Fin g)) : aux_sym_5201 Ω (aux_sym_152 (a b)) = M *ᵥ aux_sym_5201 Ω (aux_sym_152 b) := by
  obtain ⟨P, hP⟩ := aux_sym_68 s
  obtain ⟨D, hD⟩ : ∃ D : aux_sym_9092 (Fin g) →ₗ[ℚ] V (Fin g), ∀ b, P (D b) = M *ᵥ aux_sym_5201 Ω (aux_sym_152 b) - aux_sym_5201 Ω (aux_sym_152 (a b)) :=
    ⟨(P.symm.toLinearMap ∘ₗ M.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap).restrictScalars ℚ ∘ₗ aux_sym_1168 _ - aux_sym_1168 _ ∘ₗ a, fun b => by
      show P (P.symm (M *ᵥ P (aux_sym_152 b)) - aux_sym_152 (a b)) = _
      rw [map_sub, P.apply_symm_apply, hP, hP]⟩
  have m : ∀ b, D b ∈ aux_sym_5109 g := fun b => hΛ _ ((B.ker.1 _).1 (by rw [hP, hD, ← sub_self (π (a b))]; exact u.sub_mem (h b) (hπ _)))
  obtain ⟨c, hc⟩ := aux_lem_127 (m b)
  have c0 : c = 0 := aux_sym_4923 fun q => aux_decl_292.1 (by
    have e1 : aux_sym_152 (q • c) = D (q • b) := ((aux_sym_1168 _).map_smul q c).trans (by rw [map_smul, ← hc]; rfl)
    rw [e1]
    exact m _)
  have d0 : D b = 0 := by rw [← hc, c0]; exact (aux_sym_1168 _).map_zero
  exact (sub_eq_zero.1 (by rw [← hD, d0, map_zero])).symm

end aux_sym_3085.P.AuxNs292
