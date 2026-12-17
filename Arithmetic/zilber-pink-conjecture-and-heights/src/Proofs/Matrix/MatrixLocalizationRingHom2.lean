import Proofs.Derivation.DerivationMvpolyMatrix80
import Proofs.Matrix.MatrixRingHomZmodIff
import Proofs.Matrix.MatrixDetIdealDefs3
import Proofs.Padic.PadicMatrixDet

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs2628
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.aux_sym_4504.K aux_sym_6671.aux_sym_4504.A aux_sym_6671.aux_sym_4504.aux_sym_10933
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open aux_sym_7836 (aux_sym_3395)
variable {D : AuxStruct54} {C : D.AuxNs171} {p d : ℕ} {α β : aux_sym_5046 D.n ℚ} {σ : ℂ ≃+* ℂ} {y y' : aux_sym_3583 D.n ℝ} {u : ℕ → aux_sym_5046 D.n ℤ}

theorem aux_decl_62 (aux_sym_1524 : aux_sym_5566.auxDef_11238) : ringHomDef_184 := fun _ _ H s => (aux_sym_3824 aux_sym_1524 s).elim fun c g => ⟨c + 1, c.succ_pos, fun _ R k k' _ _ _ _ x x' a u h => by
  replace u : IsUnit (c.factorial : R) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial c.le_succ)) u
  have key : ∀ (k : Type) [Field k] (x : R →+* k), a.map x ∈ aux_sym_5566.G H ⊤ ⊤ ↔ a.map (algebraMap R (FractionRing R)) ∈ aux_sym_5566.G H ⊤ ⊤ :=
    fun k _ x => by
      have := RingHom.ker_isPrime x
      let L := Localization.AtPrime (RingHom.ker x)
      have u' : IsUnit (c.factorial : L) := map_natCast (algebraMap R L) _ ▸ u.map _
      have t : ∀ (k : Type) [Field k] (z : R →+* k), (∀ s : (RingHom.ker x).primeCompl, IsUnit (z s)) →
          (a.map z ∈ aux_sym_5566.G H ⊤ ⊤ ↔ a.map (algebraMap R L) ∈ aux_sym_5566.G H ⊤ ⊤) := fun k _ z i => by
        rw [← IsLocalization.lift_comp (S := L) i]
        exact ⟨g.desc (IsLocalization.lift i) u' (of_ring_hom_lem_48 (Λ := ⊤) ⟨h, fun _ _ _ => trivial⟩ (algebraMap R L)),
          aux_sym_5566.aux_sym_6413 (IsLocalization.lift i) (g.two u')⟩
      exact (t k x fun s => Ne.isUnit s.2).trans (t _ _ fun s => Ne.isUnit ((map_ne_zero_iff _ (IsFractionRing.injective R _)).2
        (ne_zero_of_map (f := x) s.2))).symm
  exact fun m => (key k' x').2 ((key k x).1 m)⟩
theorem aux_sym_294 (aux_sym_9735 : aux_sym_5566.auxDef_5027) (aux_sym_3150 : auxDef_10840) (aux_sym_3546 : aux_sym_10863) : auxDef_3543 := fun D s _ H p _ _ _ _ e σ hp h3 h q ⟨f1, f2, _⟩ => by
  have := Fact.mk hp
  obtain ⟨S, s1, -⟩ := B.aux_sym_4787 (L.det_ne_zero_lem_7 D.mem) (e ▸ σ.aux_sym_9261) f1 f2
  exact (B.eq_of_matrix_lem_217 s1 f2 (B.aux_iff_lem_91.1 (B.aux_mem_lem_2759 h3 aux_sym_9735 aux_sym_3150 (aux_mem_lem_856 h q)))).imp fun _ v => ⟨B.aux_sym_9453 aux_sym_3546 σ (e ▸ v.1), v.2⟩
theorem aux_lem_27608 (h : ∀ A, (∀ y ∈ D.X, aux_sym_2902.aux_sym_8701 D y (aux_sym_7755 A)) → α *ᵥ aux_sym_7755 A = aux_sym_7755 A) : aux_sym_10369 D α := fun a t => by
  obtain ⟨b, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) a
  choose A e using e
  have e' : aux_sym_7755 A = (b.1 : ℚ) • a := funext fun i => (e i).trans (zsmul_eq_mul _ _)
  have := h A fun y m => by
    rw [aux_sym_2902.aux_sym_8701, e', show aux_sym_8218 ((b.1 : ℚ) • a) = (b.1 : ℝ) • aux_sym_8218 a from funext fun i => by simp [aux_sym_8218], mulVec_smul, t y m, smul_zero]
  rw [e', mulVec_smul] at this
  exact smul_right_injective _ (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero b.2)) this
theorem aux_sym_4593 {γ : aux_sym_5527 D.n} (g : γ ∈ D.aux_sym_5807 3) (h : y ∈ D.X) : C.AuxNs1714 (.refl ℂ) y (aux_sym_47 γ y) fun _ => γ.1 :=
  (C.one y h _ _).2 ⟨γ, g, rfl, fun _ _ _ _ => by simp⟩
theorem aux_sym_5853 : auxDef_12047 := fun D C => have X := mem_connectedComponentIn D.mem
  ⟨fun γ g => aux_lem_27608 fun A t => funext fun i => ((Int.castRingHom ℚ).map_mulVec _ A i).symm.trans (congrArg Int.cast (sub_eq_zero.1
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (((C.wf _ _ _ _ (aux_sym_4593 g X)).2.2.2.2 _ (Nat.succ_pos _) A).2 t i) (Nat.lt_succ_self _)))),
  fun s y E d d' α β f h h' t t' q => mulVec_injective (funext fun x => by
    by_contra n
    rw [← sub_eq_zero] at n
    set w := α *ᵥ x - β *ᵥ x with hw
    have m : ∀ α : aux_sym_5046 D.n ℚ, Rat.castHom ℂ ∘ (α *ᵥ x) = aux_decl_38 α *ᵥ (Rat.castHom ℂ ∘ x) := fun α => (aux_eq_lem_1058 _ α x).symm
    have z : ∀ y ∈ D.X, aux_sym_2902.aux_sym_8701 D y w := fun y c => funext fun i => Complex.ofReal_injective (by
      have := congrFun ((f.2.2.1 (Rat.castHom ℂ ∘ (α *ᵥ x) - Rat.castHom ℂ ∘ (β *ᵥ x))).1 (by
        rw [m, m, mulVec_sub, mulVec_mulVec, mulVec_mulVec, show E * aux_decl_38 α = E * aux_decl_38 β from q, sub_self]) y c) i
      simpa [AuxStruct54.aux_sym_905, ad, mulVec, dotProduct, Matrix.sum_apply, aux_sym_135, aux_sym_8218, w] using this)
    have k : ∀ {d α}, aux_sym_10430 D D d α → aux_sym_10369 D α → (α *ᵥ x) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ w = x ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ w := fun {_ α} h t => by
      conv_lhs => rw [← t w z, ← vecMul_transpose α x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, L.aux_sym_10576.aux_sym_9261 h.2.1.1 (aux_eq_lem_8832 h)]
    have o : w ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ w = 0 := (sub_dotProduct _ _ _).trans (sub_eq_zero.2 ((k h t).trans (k h' t').symm))
    have := D.mem.2.dotProduct_mulVec_pos (x := aux_sym_8218 w) fun c => n (funext fun i => Rat.cast_eq_zero.1 (congrFun c i))
    rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z _ X, mulVec_zero, smul_zero, add_zero, one_mulVec,
      dotProduct_neg, neg_pos] at this
    exact this.ne (by simpa [mulVec, dotProduct, aux_sym_9261, aux_sym_8218] using congrArg (Rat.cast : ℚ → ℝ) o))⟩
theorem aux_sym_770 : auxDef_7474 := fun D C p v α y X γ g h σ y' u f m M j c => by
  have x : ∀ γ ∈ D.aux_sym_5807 3, ∀ y ∈ D.X, aux_sym_47 γ y ∈ D.X := fun γ g y X => aux_eq_lem_2869 γ y ▸ (aux_lem_11085 g).2.1.2 y X
  obtain ⟨γ₁, g₁, a, ⟨k, A, b⟩, o⟩ := h σ y' _ f (C.mul _ _ _ _ _ _ _ (aux_sym_4593 (inv_mem g) (x γ g y X)) ((aux_sym_3653 γ y).symm ▸ m)) M j c
  have e : ∀ U, aux_sym_3395 γ₁.1 * (α * aux_sym_3395 γ.1) - aux_sym_3395 U = (aux_sym_3395 γ₁.1 * α - aux_sym_3395 (U * γ⁻¹.1)) * aux_sym_3395 γ.1 := fun U => by
    rw [sub_mul, ← aux_eq_lem_7136, Units.inv_mul_cancel_right, mul_assoc]
  refine ⟨γ₁, g₁, ((aux_lem_12298 α _ y).trans (congrArg _ (aux_eq_lem_2869 γ y))).symm ▸ a, ⟨k, A * γ.1, (congrArg _ (e _)).trans ?_⟩, fun z i t => ?_⟩
  · exact (smul_mul_assoc _ _ _).symm.trans ((congrArg (· * _) b).trans ((smul_mul_assoc _ _ _).trans (congrArg _ (aux_eq_lem_7136 _ _).symm)))
  · rw [show AuxNs6498.aux_sym_3395 γ₁.1 * (α * AuxNs6498.aux_sym_3395 γ.1) - AuxNs6498.aux_sym_3395 (u _) = _ from e _, aux_eq_lem_12289, ← mulVec_mulVec]
    refine o _ (fun i' => show ∑ l, aux_decl_38 (aux_sym_3395 γ.1) i' l * z l ∈ v.V from sum_mem fun l _ => mul_mem (by simp [aux_sym_3395]) (i l)) fun y X => ?_
    have := congrArg (· *ᵥ z) (B.aux_lem_29620 (Rat.castHom ℂ) (aux_lem_11085 g).2.1.1 (aux_sym_135 (aux_sym_47 γ⁻¹ y)))
    simp only [← mulVec_mulVec, show ad D.L ℂ _ *ᵥ z = 0 from t _ (x _ (inv_mem g) y X), mulVec_zero] at this
    rw [← aux_sym_3653 γ⁻¹ y, inv_inv, AuxStruct54.aux_sym_905]
    refine (congrArg (ad D.L ℂ · *ᵥ _) (funext fun i => ?_)).trans this.symm
    simp [aux_sym_135, aux_sym_47, aux_sym_5088, mulVec, dotProduct]
variable [Fact p.Prime] (h3 : 3 < p)
include h3
omit h3 in
theorem aux_exists_lem_455 (m : C.AuxNs1714 σ y y' u) : ∃ a : aux_sym_5046 D.n (aux_sym_1633 p), AuxNs6770 u a :=
  aux_decl_25 aux_decl_168 (fun M => aux_sym_4055 p (aux_sym_3395 (u M))) fun M M' c _ d => aux_lem_27584 ((C.wf _ _ _ _ m).2.2.2.1 M M' c d)
theorem aux_lem_15715 (m : C.AuxNs1714 σ y y' u) (l : AuxNs6770 u (aux_sym_4055 p β)) : aux_sym_10369 D β := aux_lem_27608 fun A t => funext fun i =>
  have k : AuxNs6770 (fun _ => of fun i _ => A i) (aux_sym_4055 p (aux_sym_3395 (of fun i _ => A i))) := fun _ _ _ => aux_sym_6933
  congrFun₂ (aux_lem_30062 ((aux_eq_lem_7517 _ _).trans (aux_eq_lem_11561 h3 (aux_lem_17243 l k)
    (aux_lem_7017 k fun N n i _ => ((C.wf _ _ _ _ m).2.2.2.2 N n A).2 t i)))) i i
omit h3 in
theorem aux_eq_lem_1360 (c : d.Coprime p) (l : AuxNs6770 u (aux_sym_4055 p β)) (h : ∃ A, aux_sym_3395 A = ((d * p * d : ℕ) : ℚ) • β) : ∃ A, aux_sym_3395 A = (p : ℚ) • β := by
  obtain ⟨k, A, e⟩ := aux_lem_19064 one_pos (l 1 one_pos (Nat.coprime_one_left p))
  obtain ⟨B, b⟩ := h
  obtain ⟨s, t, q⟩ := Nat.isCoprime_iff_coprime.2 ((c.mul_left c).pow_right k)
  refine ⟨s • B + (t * p) • ((p : ℤ) ^ k • u 1 - A), Matrix.ext fun i j => ?_⟩
  have e := congrFun₂ e i j
  have b := congrFun₂ b i j
  have q := congrArg (Int.cast : ℤ → ℚ) q
  simp only [aux_sym_3395, map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul] at e b ⊢
  push_cast at e b q ⊢
  linear_combination s * b + t * p * e + p * β i j * q
omit h3
omit [Fact p.Prime] in
theorem aux_sym_1032 (fn : auxDef_5492) : auxDef_13518 := fun D C p v r m c 𝔱 δ σ u hp h3 s hd f fx mk => by
  have := Fact.mk hp
  have l : AuxNs6770 u (aux_sym_4055 p δ) := fun M M0 k => by
    obtain ⟨γ, g, a, b, -⟩ := s.aux_sym_6874.1 σ c u f mk M 0 k
    rw [fx] at a
    have t := aux_lem_707 (fun _ => aux_lem_23385 (u (3 * M))) (of_prime_lem_170 (inv_mem (((s.aux_sym_8097 M 0 k).1 c c (aux_lem_31002 (aux_lem_7191 (aux_lem_32588 a)))).2 γ g a).1) hp)
    have t' := aux_lem_25963 (fun _ => aux_lem_24390 γ⁻¹) (of_prime_lem_86 hp b)
    rw [← aux_eq_lem_7517, ← mul_assoc, ← show aux_sym_5088 _ = _ * AuxNs6498.aux_sym_3395 _ from aux_lem_23664 _ γ, inv_mul_cancel, aux_eq_lem_11171, one_mul] at t'
    rw [one_mul] at t
    exact aux_lem_30736 (aux_lem_27584 ((C.wf _ _ _ _ mk).2.2.2.1 M (3 * M) (by omega) (Dvd.intro_left 3 rfl)))
      (aux_lem_7756 (Dvd.intro_left 3 rfl) (aux_lem_4726 (aux_lem_30736 t' t)))
  refine ⟨aux_lem_15715 h3 mk l, fun d α k hk => ?_⟩
  obtain ⟨d0, -, h1, h2, h4, h5⟩ := aux_iff_lem_2089.1 hk
  obtain ⟨z, u', m', -⟩ := (C.ex 3 σ three_pos dvd_rfl (s.fix σ (.inl f)).1).1 _ (h1.2 c (C.wf _ _ _ _ mk).1)
  obtain ⟨a, l'⟩ := aux_exists_lem_455 (p := p) m'
  obtain ⟨α', g, t, rfl⟩ := fn D D C C σ α c c z u u' h1 mk m'
  obtain ⟨β', g', t', -⟩ := fn D D C C σ α⁻¹ _ _ c u' u h2 m' (show C.AuxNs1714 σ (aux_sym_79 α⁻¹ (aux_sym_79 α c)) c u by
    rwa [← aux_lem_12298, aux_eq_lem_14076 hk, aux_lem_7875])
  have q := aux_eq_lem_8061 h3 t l l'
  have i : β' * α' = 1 := aux_lem_30062 (aux_eq_lem_10746 h3 (aux_mem_lem_2260 hd) (by
    rw [aux_eq_lem_7517, mul_assoc, q, ← mul_assoc, aux_eq_lem_8061 h3 t' l' l, mul_assoc, aux_eq_lem_12667 hk, aux_eq_lem_7028, mul_one, one_mul]))
  obtain rfl := inv_eq_left_inv i
  have hk' := aux_iff_lem_2089.2 ⟨d0, mul_eq_one_comm.1 i, g, g', aux_lem_27155 t mk h4, aux_lem_27155 t' m' h5⟩
  obtain rfl : aux_sym_4055 p (α' * δ * α⁻¹) = a := by rw [aux_eq_lem_7517, aux_eq_lem_7517, q, mul_assoc, aux_eq_lem_12394 hk, mul_one]
  have hb := aux_lem_5129 (aux_lem_5129 hk' hd) (aux_lem_33225 hk)
  obtain ⟨-, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ := aux_iff_lem_2089.1 hb
  obtain ⟨w, aux_sym_4542, hw⟩ := C.inv _ _ _ _ m'
  obtain ⟨b, lb⟩ := aux_exists_lem_455 (p := p) aux_sym_4542
  obtain rfl : b = _ := (inv_eq_left_inv (aux_eq_lem_11561 h3 (aux_lem_17243 lb l') fun M M0 _ => by
    rw [← aux_eq_lem_7028, ← aux_sym_1308]; exact aux_lem_27584 (hw M M0))).symm.trans (aux_eq_lem_13502 hb)
  have e : α' * δ * α⁻¹ * α = α' * δ := by rw [mul_assoc, aux_eq_lem_14076 hk, mul_one]
  exact ⟨α', _, u', hk', m', t, e, ⟨aux_iff_lem_2089.2 ⟨hp.pos, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_eq_lem_1360 k l' aux_sym_9087, aux_eq_lem_1360 k lb aux_sym_7089⟩, aux_sym_1308 ▸ aux_lem_19064 three_pos
    (aux_lem_30736 (aux_lem_4726 (l' 3 three_pos (aux_sym_10146 h3))) (aux_lem_27584 (C.wf _ _ _ _ m').2.2.1)), d, α, α', k, hk, hk', e⟩, aux_lem_15715 h3 m' l'⟩

end aux_sym_6671.AuxNs2628
