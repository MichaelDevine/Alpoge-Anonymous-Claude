import Proofs.Matrix.MatrixZmodPrime35
import Proofs.Submodule.SubmoduleAlgHomZmod

section

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_4249.aux_sym_1256

namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209.AuxNs2414

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ)

private theorem aux_eq_lem_9662 {n : AuxNs5727 Ω} {y : Ω.F} (h : n.AuxNs5301 y) (D : ℕ) (t : (aux_sym_7932 p)ˣ) :
    auxDef_4375 (n.tor p D t) • y = y :=
  aux_eq_lem_16080 fun a => AuxNs5727.aux_lem_17870 (h a) _

theorem aux_lem_11793 {M : aux_sym_3844.{0} (aux_sym_7932 p)} {φ : Ω.toAuxStruct26.Hom M.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 φ) (D : ℕ)
    (x : AuxNs265 p) (y : Ω.F) :
    aux_sym_2222 h (auxDef_4375 (aux_decl_711 X.aux_sym_3472 D x) • y) =
        auxDef_4375 (aux_decl_711 (fun z => (X.aux_sym_3472 z).map h) D x) • aux_sym_2222 h y := by
  rw [aux_eq_lem_3124]
  congr 2
  rw [aux_decl_711, aux_decl_711, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => eq_of_zmod_lem_377 X.aux_sym_3472 D h _ _)

private theorem witt_eq_lem_35 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : aux_sym_7932 p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : aux_sym_7932 p) * WittVector.teichmuller p (-1 : aux_sym_7932 p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have h2 : (WittVector.teichmuller p (-1 : aux_sym_7932 p) - 1) *
      (WittVector.teichmuller p (-1 : aux_sym_7932 p) + 1) = 0 := by
    rw [mul_add, sub_mul, sub_mul, sq]; ring
  rcases mul_eq_zero.1 h2 with h | h
  · exfalso
    have c := congrArg (fun x : AuxNs265 p => x.coeff 0) (sub_eq_zero.1 h)
    simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at c
    have two : (2 : aux_sym_7932 p) = 0 := by linear_combination -c
    have aux_sym_4175 : ((2 : ℕ) : aux_sym_7932 p) = 0 := by exact_mod_cast two
    rw [CharP.cast_eq_zero_iff (aux_sym_7932 p) p] at aux_sym_4175
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 aux_sym_4175)
  · exact eq_neg_of_add_eq_zero_left h

theorem witt_eq_lem_33 (hp : p ≠ 2) (t : aux_sym_7932 p) :
    WittVector.teichmuller p (-t) = -WittVector.teichmuller p t := by
  rw [← neg_one_mul, map_mul, witt_eq_lem_35 hp, neg_one_mul]

theorem aux_eq_lem_458 (D k : ℕ) (t : aux_sym_7932 p) : auxDef_13542 (D + k) t ^ p ^ k = auxDef_13542 D t := by
  apply (iterateFrobeniusEquiv (aux_sym_7932 p) p D).injective
  rw [auxDef_13542, auxDef_13542, RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_apply,
      iterateFrobenius_def,
    ← pow_mul, ← pow_add, add_comm k D, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem aux_eq_lem_12603 (D : ℕ) (t : aux_sym_7932 p) : auxDef_13542 D t ^ p ^ D = t := by
  rw [auxDef_13542, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]

theorem witt_lem_37 (D : ℕ) (t : aux_sym_7932 p) :
    aux_decl_711 X.aux_sym_3472 D (WittVector.teichmuller p (auxDef_13542 (D + m) t)) =
            zmodDef_163 X.aux_sym_3472 D 1 (auxDef_13542 D t) := by
  rw [aux_decl_711, List.ofFn_succ, List.prod_cons, List.prod_eq_one, mul_one]
  · simp only [Fin.val_zero, pow_zero, WittVector.teichmuller_coeff_zero, Nat.add_sub_cancel,
        Nat.sub_zero,
      aux_eq_lem_458]
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    rw [Fin.val_succ, WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _),
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), eq_of_zmod_lem_83]

theorem zmod_lem_155 (D : ℕ) (τ : aux_sym_7932 p) :
    X.aux_sym_9569 D [((2⁻¹ : ZMod (p ^ (m + 1))) • aux_sym_253 1, τ), (-((2⁻¹ : ZMod (p ^ (m + 1))) • aux_sym_253 1), -τ)] =
      auxDef_4375 (zmodDef_163 X.aux_sym_3472 D 1 τ) • X.ζ (aux_sym_251 (aux_sym_253 0)) := by
  rw [AuxNs2134.of_zmod_lem_95, one_mul, AuxNs2134.aux_sym_9569, AuxNs2134.aux_sym_10449]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem aux_eq_lem_12921 (D : ℕ) (t : (aux_sym_7932 p)ˣ) :
    X.aux_sym_9569 D [(aux_sym_253 1, (t : aux_sym_7932 p))] = auxDef_4375 ((X.aux_sym_1545 0).tor p D t)⁻¹ • X.ζ (aux_sym_251 (aux_sym_253 0 + aux_sym_253 1)) := by
  have hk : (X.aux_sym_1545 0).AuxNs5301 (X.aux_sym_1545 0).up := (X.aux_lem_31164 _ _).1
  rw [AuxNs2134.aux_sym_9569, AuxNs2134.aux_sym_10449]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [AuxNs2134.aux_sym_9676, dite_eq_right t.ne_zero]
  simp only [Units.mk0_val, mul_smul]
  rw [← X.aux_eq_lem_13061, aux_eq_lem_9662 hk, X.aux_eq_lem_13061, X.aux_eq_lem_3935 _ (.inl (Submodule.fg_span_singleton _)), aux_eq_lem_11027,
      aux_eq_lem_14912]
  congr 3
  simp

private theorem aux_lem_17626 {k : ℕ} {x y z : ZMod (p ^ k)} (h : x - y - z = 0) :
    (p : AuxNs265 p) ^ k ∣ (x.val : AuxNs265 p) - y.val - z.val := by
  have hz : (((x.val : ℤ) - y.val - z.val : ℤ) : ZMod (p ^ k)) = 0 := by
    push_cast
    simpa only [ZMod.natCast_val, ZMod.cast_id', id] using h
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).1 hz
  refine ⟨(c : AuxNs265 p), ?_⟩
  have e := congrArg (Int.cast : ℤ → AuxNs265 p) hc
  push_cast at e
  exact e

theorem zmod_lem_116 (hp : p ≠ 2) (t : aux_sym_7932 p) :
    (wittListSumDef [((2⁻¹ : ZMod (p ^ (m + 1))) • (aux_sym_253 1 : aux_sym_7019 p m), t),
        (-((2⁻¹ : ZMod (p ^ (m + 1))) • aux_sym_253 1), -t)]).aux_decl_141
      (m + 1) (wittListSumDef [((aux_sym_253 1 : aux_sym_7019 p m), t)]) := by
  have two : (2 : ZMod (p ^ (m + 1))) * 2⁻¹ = 1 := by
    have aux_sym_1175 : Nat.Coprime 2 (p ^ (m + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp))
    exact ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime 2 aux_sym_1175).isUnit
  intro l
  simp only [wittListSumDef, auxDef_546, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.mapRange_apply,
        smul_eq_mul,
    witt_eq_lem_33 hp, neg_mul]
  have d := aux_lem_17626 (p := p) (x := ((2⁻¹ : ZMod (p ^ (m + 1))) • aux_sym_253 1 : aux_sym_7019 p m) l)
    (y := (-((2⁻¹ : ZMod (p ^ (m + 1))) • aux_sym_253 1) : aux_sym_7019 p m) l) (z := (aux_sym_253 1 : aux_sym_7019 p m) l) (by
      simp only [Finsupp.smul_apply, Finsupp.coe_neg, Pi.neg_apply, smul_eq_mul, sub_neg_eq_add]
      linear_combination (aux_sym_253 1 : aux_sym_7019 p m) l * two)
  convert dvd_mul_of_dvd_right d (WittVector.teichmuller p t) using 1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  ring

omit [Fact p.Prime] in
private theorem aux_eq_lem_13473 {u v : aux_sym_7019 p m} {i : ℕ} (hu : u i = 1) (aux_sym_6589 : v i = 0) :
    aux_sym_251 u ⊓ aux_sym_251 v = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hx, hx'⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx'
  have e := congrArg (· i) hd
  simp only [Finsupp.smul_apply, hu, aux_sym_6589, smul_eq_mul, mul_zero, mul_one] at e
  rw [← e, zero_smul]

private theorem aux_eq_lem_8038 {u v : aux_sym_7019 p m} {i : ℕ} (hu : u i = 1) (aux_sym_6589 : v i = 0) :
    X.ζ (aux_sym_251 u ⊔ aux_sym_251 v) = X.ζ (aux_sym_251 u) ⊞₂ X.ζ (aux_sym_251 v) := by
  rw [X.aux_sym_8186.mod _ _ (.inl (Submodule.fg_span_singleton _)) (.inl (Submodule.fg_span_singleton _)),
    aux_eq_lem_13473 hu aux_sym_6589, X.aux_sym_8186.bot, aux_sym_4274]

theorem aux_lem_7061 {a b : ℕ} (h : a ≠ b) (s : ZMod (p ^ (m + 1))) :
    AuxNs6353.AuxNs3026 X a b s = X.ζ (aux_sym_251 (aux_sym_253 a + s • aux_sym_253 b)) ⊞₂ X.ζ
        (aux_sym_251 ((p : ZMod (p ^ (m + 1))) • aux_sym_253 b)) := by
  rw [AuxNs6353.AuxNs3026, aux_sym_4184, pow_zero, one_smul, zero_add, pow_one,
      ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact aux_eq_lem_8038 X (i := a) (by simp [h.symm]) (by simp [h.symm])

private theorem aux_lem_19326 {a b : ℕ} (h : a ≠ b) :
    AuxNs6353.aux_sym_106 X a b ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) =
    AuxNs6353.AuxNs3026 X a b 0 ⊞₂ (AuxNs6353.aux_sym_5601 X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := aux_eq_lem_329 (p := p) (m := m) h
  have fib := X.aux_sym_8186.zmod_fld_7 g 0
  rw [AuxNs6353.eq_of_zmod_lem_34 h₀ h₁, AuxNs6353.eq_of_zmod_lem_34 h₀ h₁, h₀, h₁, ZMod.val_zero,
      Nat.cast_zero, aux_sym_7494,
    ← AuxNs6353.aux_eq_lem_9713 X h] at fib
  have zero : aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : aux_sym_7932 p) :=
    congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (aux_sym_7932 p)))
  rwa [zero] at fib

theorem aux_lem_22470 : AuxNs6353.aux_sym_8 X 0 1 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) =
    X.ζ (aux_sym_251 (aux_sym_253 0)) ⊞₂ X.ζ (aux_sym_251 ((p : ZMod (p ^ (m + 1))) • aux_sym_253 1)) := by
  have e := (AuxNs6353.aux_sym_5601 X 0 1).aux_sym_2786.aux_lem_114 (AuxNs6353.aux_lem_31453 X zero_ne_one _)
    (AuxNs6353.of_zmod_lem_172 X zero_ne_one 0)
        ((AuxNs6353.aux_sym_6982 X zero_ne_one _).symm.trans (aux_lem_19326 X zero_ne_one))
  rw [e, aux_lem_7061 X zero_ne_one, zero_smul, add_zero]

omit [Fact p.Prime] in
private theorem aux_eq_lem_497 : (aux_sym_4184 0 0 1 1 : aux_sym_10453 p m) = aux_sym_4184 0 1 0 1 := by
  have key : ∀ a b : ℕ, (aux_sym_4184 0 a b 1 : aux_sym_10453 p m) ≤ aux_sym_4184 0 b a 1 := fun a b => by
    simp only [aux_sym_4184, pow_zero, one_smul, zero_add, pow_one]
    have e : (aux_sym_253 a + aux_sym_253 b : aux_sym_7019 p m) = aux_sym_253 b + aux_sym_253 a := add_comm _ _
    have hm : (p • aux_sym_253 b : aux_sym_7019 p m) = p • (aux_sym_253 b + aux_sym_253 a) + -(p • aux_sym_253 a) := by rw [smul_add]; abel
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup_left
      (e ▸ Submodule.mem_span_singleton_self _)))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (hm ▸ Submodule.add_mem _
        (Submodule.mem_sup_left (nsmul_mem (Submodule.mem_span_singleton_self _) p))
        (Submodule.mem_sup_right (neg_mem (Submodule.mem_span_singleton_self _)))))
  exact le_antisymm (key 0 1) (key 1 0)

private theorem aux_eq_lem_10704 : AuxNs6353.AuxNs3026 X 0 1 1 = AuxNs6353.AuxNs3026 X 1 0 1 := by
  rw [AuxNs6353.AuxNs3026, AuxNs6353.AuxNs3026, aux_eq_lem_497]

private theorem aux_lem_8384 : AuxNs6353.aux_sym_106 X 0 1 ∞ =
    AuxNs6353.aux_sym_106 X 1 0 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
  classical
  let γ : GL (Fin 2) (aux_sym_7932 p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)
  have e₀ : γ • ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = (1 : aux_sym_7932 p) := by
    simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint (aux_sym_7932 p)) = (0 : aux_sym_7932 p) := by simp [γ, OnePoint.smul_infty_eq_ite]
  have nodes : (auxDef_8627 p).image (γ • ·) = auxDef_8627 p := by
    simp only [auxDef_8627, Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [AuxNs6353.aux_sym_106, AuxNs6353.aux_sym_106, AuxNs6353.aux_decl_602, AuxNs6353.aux_decl_602,
    ← aux_eq_lem_11481 p _ (aux_sym_8347 _ _ _) ∞ γ, nodes, e]
  refine aux_eq_lem_12947 p _ _ _ _ (AuxNs6353.aux_iff_lem_2075.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 e.symm, AuxNs6353.aux_eq_lem_1041, AuxNs6353.aux_eq_lem_5371]
  · rw [inv_smul_eq_iff.2 e₁.symm, AuxNs6353.aux_eq_lem_7447, AuxNs6353.aux_eq_lem_7447, aux_eq_lem_10704]
  · rw [inv_smul_eq_iff.2 e₀.symm, AuxNs6353.aux_eq_lem_5371, AuxNs6353.aux_eq_lem_1041]

theorem zmod_lem_32 : AuxNs6353.aux_sym_8 X 0 1 ∞ =
    X.ζ (aux_sym_251 (aux_sym_253 1)) ⊞₂ X.ζ (aux_sym_251 ((p : ZMod (p ^ (m + 1))) • aux_sym_253 0)) := by
  have aux_sym_6589 : AuxNs6353.aux_sym_5601 X 1 0 = AuxNs6353.aux_sym_5601 X 0 1 := by
    simp only [AuxNs6353.aux_sym_5601, AuxNs6353.aux_sym_4640, add_comm]
  have keep := AuxNs6353.of_zmod_lem_172 X one_ne_zero 0
  have aux_sym_2220 := aux_lem_19326 X one_ne_zero
  rw [aux_sym_6589] at keep aux_sym_2220
  have e := (AuxNs6353.aux_sym_5601 X 0 1).aux_sym_2786.aux_lem_114 (AuxNs6353.aux_lem_31453 X zero_ne_one _) keep
    ((AuxNs6353.aux_sym_6982 X zero_ne_one _).symm.trans ((aux_lem_8384 X).trans aux_sym_2220))
  rw [e, aux_lem_7061 X one_ne_zero, zero_smul, add_zero]

private theorem aux_eq_lem_1999 {n : AuxNs5727 Ω} {y : Ω.F} (h : n.AuxNs5301 y) (D : ℕ) (t : (aux_sym_7932 p)ˣ) :
    auxDef_4375 (n.tor p D t)⁻¹ • y = y := by
  rw [map_inv, inv_smul_eq_iff, aux_eq_lem_9662 h]

theorem witt_zmod_lem (hp : p ≠ 2) (hX : eventuallyFilterListDef X) (t : (aux_sym_7932 p)ˣ) :
    eventuallyFilterDef_6 p (fun D => auxDef_4375 (aux_decl_711 X.aux_sym_3472 D
        (WittVector.teichmuller p (auxDef_13542 (D + m) (t : aux_sym_7932 p)))) •
        X.ζ (aux_sym_251 (aux_sym_253 0)) ⊞₂ X.ζ (aux_sym_251 ((p : ZMod (p ^ (m + 1))) • aux_sym_253 1)))
            (AuxNs6353.aux_sym_8 X 0 1 (t : aux_sym_7932 p)) := by
  have h_step_50299 : (X.aux_sym_1545 0).AuxNs5301 (X.ζ (aux_sym_251 ((p : ZMod (p ^ (m + 1))) • aux_sym_253 1))) := by
    rw [← X.aux_eq_lem_9714]
    exact X.aux_lem_5386 0 (.inl (Submodule.fg_span_singleton _))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (aux_iff_lem_1533.2 (by simp)))
  obtain ⟨c, hc⟩ := hX [((2⁻¹ : ZMod (p ^ (m + 1))) • (aux_sym_253 1 : aux_sym_7019 p m), (t : aux_sym_7932 p)),
    (-((2⁻¹ : ZMod (p ^ (m + 1))) • aux_sym_253 1), -(t : aux_sym_7932 p))] [((aux_sym_253 1 : aux_sym_7019 p m), (t : aux_sym_7932 p))] (by simp)
        (by simp)
    (zmod_lem_116 hp t)
  refine ⟨c + 3, hc.mono fun D hD => ?_⟩
  have aux_sym_3679 := aux_lem_29711 (AuxNs6353.aux_eq_zero_lem_1810 X 0) (AuxNs6353.aux_eq_lem_11583 X zero_ne_one) D
      (auxDef_10369 D t)
  have e : ((auxDef_10369 D t : (aux_sym_7932 p)ˣ) : aux_sym_7932 p) = auxDef_13542 D t := rfl
  have hR : auxDef_4375 ((X.aux_sym_1545 0).tor p D (auxDef_10369 D t))⁻¹ • AuxNs6353.AuxNs3026 X 0 1 1 =
      X.aux_sym_9569 D [((aux_sym_253 1 : aux_sym_7019 p m), ((auxDef_10369 D t : (aux_sym_7932 p)ˣ) : aux_sym_7932 p))] ⊞₂ X.ζ
          (aux_sym_251 ((p : ZMod (p ^ (m + 1))) • aux_sym_253 1)) := by
    rw [aux_lem_7061 X zero_ne_one, one_smul, AuxNs723.aux_sym_7451, aux_eq_lem_1999 h_step_50299, aux_eq_lem_12921]
  rw [e, aux_eq_lem_12603, hR] at aux_sym_3679
  have hw : X.aux_sym_9569 D (listDef_31 D [((2⁻¹ : ZMod (p ^ (m + 1))) • (aux_sym_253 1 : aux_sym_7019 p m), (t : aux_sym_7932 p)),
      (-((2⁻¹ : ZMod (p ^ (m + 1))) • aux_sym_253 1), -(t : aux_sym_7932 p))]) =
      auxDef_4375 (aux_decl_711 X.aux_sym_3472 D (WittVector.teichmuller p (auxDef_13542 (D + m) (t : aux_sym_7932 p)))) • X.ζ
          (aux_sym_251 (aux_sym_253 0)) := by
    rw [witt_lem_37, ← zmod_lem_155]
    simp [listDef_31, auxDef_13542]
  rw [hw] at hD
  have key := (hD.box (aux_sym_7087.aux_sym_169 (X.ζ (aux_sym_251 ((p : ZMod (p ^ (m + 1))) • aux_sym_253 1))) le_rfl)).trans
      aux_sym_3679.symm
  refine key.mono (le_of_eq ?_)
  simp only [add_zero, add_div]

end Omega
end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209.AuxNs2414

end

end

section

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_4249.aux_sym_1256

namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209.AuxNs2044

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ)

abbrev aux_sym_5632 : aux_sym_1256.aux_sym_3096 p Ω :=
  aux_sym_48 p (auxDef_8627 p) (aux_sym_8347 (X.aux_sym_1545 0).up (AuxNs6353.AuxNs3026 X 0 1 1) (X.aux_sym_1545 0).aux_sym_9054)

theorem aux_eq_lem_6962 (s : OnePoint (aux_sym_7932 p)) : (aux_sym_5632 X).aux_sym_347 s = AuxNs6353.aux_sym_8 X 0 1 s := aux_eq_lem_14502 p _ _ s

private theorem card_eq_lem_39 : (auxDef_8627 p).card = 3 := by
  classical
  simp [auxDef_8627]

private theorem sum_eq_lem_241 (f : OnePoint (aux_sym_7932 p) → ℝ) :
    ∑ v ∈ auxDef_8627 p, f v = f ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) + f
        ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) + f ∞ := by
  classical
  simp [auxDef_8627, Finset.sum_insert, add_assoc]

theorem aux_le_lem_1000 (t : aux_sym_7932 p) (aux_sym_9449 : t ≠ 0) (aux_sym_799 : t ≠ 1) :
    aux_sym_2804 (aux_sym_5632 X) ^ 2 ≤ (aux_sym_5632 X).aux_sym_281 (t : aux_sym_7932 p) ((aux_sym_5632 X).aux_sym_347 (t : aux_sym_7932 p)) := by
  have hs : ((t : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) ∉ auxDef_8627 p := by simp [auxDef_8627, aux_sym_9449, aux_sym_799]
  have := le_of_nnreal_card_lem p (auxDef_8627 p) (aux_sym_8347 (X.aux_sym_1545 0).up (AuxNs6353.AuxNs3026 X 0 1 1) (X.aux_sym_1545 0).aux_sym_9054)
      (by rw [card_eq_lem_39]; norm_num)
    hs 1 (by rw [card_eq_lem_39]; norm_num) one_ne_zero (aux_sym_5632 X)
  rw [aux_sym_2604, NNReal.coe_one, div_one, inv_one, one_smul, ← aux_eq_lem_14502] at this
  exact this

private theorem aux_lem_23674 :
    (aux_sym_5632 X).aux_sym_281 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) (X.aux_sym_1545 0).up + (aux_sym_5632 X).aux_sym_281
        ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))
        (AuxNs6353.AuxNs3026 X 0 1 1) + (aux_sym_5632 X).aux_sym_281 ∞ (X.aux_sym_1545 0).aux_sym_9054 - (aux_sym_5632 X).aux_sym_92 =
            aux_sym_2804 (aux_sym_5632 X) ^ 2 := by
  have H := (aux_lem_17755 p (auxDef_8627 p) (aux_sym_8347 (X.aux_sym_1545 0).up (AuxNs6353.AuxNs3026 X 0 1 1) (X.aux_sym_1545 0).aux_sym_9054)).eq
  rw [aux_sym_10033.AuxNs4528.AuxNs6552, sum_eq_lem_241, AuxNs6353.aux_eq_lem_5371, AuxNs6353.aux_eq_lem_7447,
      AuxNs6353.aux_eq_lem_1041] at H
  exact H

private theorem aux_le_lem_10309 :
    (aux_sym_5632 X).aux_sym_281 ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) (AuxNs6353.AuxNs3026 X 0 1 1) ≤ aux_sym_2804 (aux_sym_5632 X) ^ 2 := by
  have h := aux_sym_10033.AuxNs4528.aux_le_lem_9326 (aux_sym_5632 X) ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) (AuxNs6353.AuxNs3026 X 0 1 1)
  have fib : (aux_sym_5632 X).aux_sym_347 ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = AuxNs6353.AuxNs3026 X 0 1 1 := by
    rw [aux_eq_lem_6962]; exact AuxNs6353.aux_eq_lem_11583 X zero_ne_one
  have n := aux_sym_10033.AuxNs4528.aux_eq_lem_8989 (aux_sym_5632 X) ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))
  rw [fib] at h n
  rwa [aux_sym_2604, n] at h

theorem aux_le_lem_2988 (hsum : aux_sym_6129 (X.aux_sym_1545 0).up (AuxNs6353.aux_sym_8 X 0 1 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) +
      aux_sym_6129 (X.aux_sym_1545 0).aux_sym_9054 (AuxNs6353.aux_sym_8 X 0 1 ∞) ≤ κ) : (aux_sym_5632 X).aux_sym_92 ≤ κ := by
  have e := aux_lem_23674 X
  have h0 := aux_sym_10033.AuxNs4528.aux_le_lem_9326 (aux_sym_5632 X) ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) (X.aux_sym_1545 0).up
  have hinf := aux_sym_10033.AuxNs4528.aux_le_lem_9326 (aux_sym_5632 X) ∞ (X.aux_sym_1545 0).aux_sym_9054
  rw [aux_eq_lem_6962] at h0 hinf
  linarith [aux_le_lem_10309 X]

theorem aux_le_lem_606 (hgen : ∃ a b : aux_sym_7932 p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ aux_sym_2804 (aux_sym_5632 X) ^ 2 - aux_sym_6129 (AuxNs6353.aux_sym_8 X 0 1 (a : aux_sym_7932 p))
          (AuxNs6353.aux_sym_8 X 0 1 (b : aux_sym_7932 p))) :
    κ ≤ (aux_sym_5632 X).aux_sym_92 := by
  obtain ⟨a, b, hab, ha0, aux_sym_4153, aux_sym_989, hb1, hk⟩ := hgen
  have fin : (aux_sym_5632 X).AuxNs1207 :=
    (aux_lem_17755 p (auxDef_8627 p) (aux_sym_8347 (X.aux_sym_1545 0).up (AuxNs6353.AuxNs3026 X 0 1 1) (X.aux_sym_1545 0).aux_sym_9054)).fin
  rw [← aux_eq_lem_6962, ← aux_eq_lem_6962] at hk
  have aux_sym_5630 := aux_sym_1955 p (a := ((a : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) (b := ((b : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)))
    (by simpa using hab) ((aux_sym_5632 X).aux_sym_347 (a : aux_sym_7932 p)) ((aux_sym_5632 X).aux_sym_347 (b : aux_sym_7932 p)) fin
  have aux_sym_741 := aux_le_lem_1000 X a ha0 aux_sym_4153
  have aux_sym_3044 := aux_le_lem_1000 X b aux_sym_989 hb1
  have box := aux_sym_10033.AuxNs4528.aux_le_lem_10053 (aux_sym_5632 X) ((a : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) 0
    ((aux_sym_5632 X).aux_sym_347 (a : aux_sym_7932 p) ⊞₂ (aux_sym_5632 X).aux_sym_347 (b : aux_sym_7932 p))
  rw [aux_sym_10033.AuxNs4528.aux_eq_zero_lem_1836, zero_add, aux_sym_7494 0, aux_sym_4274] at box
  have h_step_47729 := aux_sym_10033.AuxNs4528.aux_le_lem_9326 (aux_sym_5632 X) ((a : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))
    ((aux_sym_5632 X).aux_sym_347 (a : aux_sym_7932 p) ⊞₂ (aux_sym_5632 X).aux_sym_347 (b : aux_sym_7932 p))
  have self := AuxNs3948.aux_eq_lem_5545 ((aux_sym_5632 X).aux_sym_347 (a : aux_sym_7932 p)) ((aux_sym_5632 X).aux_sym_347 (b : aux_sym_7932 p))
  have aux_sym_8270 : aux_sym_2804 ((aux_sym_5632 X).aux_sym_347 (a : aux_sym_7932 p)) = aux_sym_2804 (aux_sym_5632 X) := aux_sym_10033.AuxNs4528.aux_eq_lem_8989 _ _
  have c1 := aux_sym_876 (aux_sym_5632 X) (aux_sym_10033.AuxNs4528.aux_sym_2745 (aux_sym_10033.AuxNs1460.aux_decl_111 (aux_sym_7932 p) p)
    ((aux_sym_5632 X).aux_sym_347 (a : aux_sym_7932 p) ⊞₂ (aux_sym_5632 X).aux_sym_347 (b : aux_sym_7932 p)))
  have c2 := aux_sym_876 ((aux_sym_5632 X).aux_sym_347 (a : aux_sym_7932 p) ⊞₂ (aux_sym_5632 X).aux_sym_347 (b : aux_sym_7932 p))
      ((aux_sym_5632 X).aux_sym_347 (a : aux_sym_7932 p))
  have h_step_30836 : aux_sym_2804 ((aux_sym_5632 X).aux_sym_347 (a : aux_sym_7932 p)) ^ 2 = aux_sym_2804 (aux_sym_5632 X) ^ 2 := by rw [aux_sym_8270]
  linarith

theorem aux_le_lem_5989 (hsum : aux_sym_6129 (X.aux_sym_1545 0).up (AuxNs6353.aux_sym_8 X 0 1 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) +
      aux_sym_6129 (X.aux_sym_1545 0).aux_sym_9054 (AuxNs6353.aux_sym_8 X 0 1 ∞) ≤ κ) (aux_sym_4448 : κ ≤ (aux_sym_5632 X).aux_sym_92) :
    aux_sym_2804 (aux_sym_5632 X) ^ 2 ≤
      (aux_sym_5632 X).aux_sym_281 ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))
          ((aux_sym_5632 X).aux_sym_347 ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) := by
  have e := aux_lem_23674 X
  have h0 := aux_sym_10033.AuxNs4528.aux_le_lem_9326 (aux_sym_5632 X) ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) (X.aux_sym_1545 0).up
  have hinf := aux_sym_10033.AuxNs4528.aux_le_lem_9326 (aux_sym_5632 X) ∞ (X.aux_sym_1545 0).aux_sym_9054
  rw [aux_eq_lem_6962] at h0 hinf
  rw [aux_eq_lem_6962, AuxNs6353.aux_eq_lem_11583 X zero_ne_one]
  linarith

open Classical in
private def aux_sym_159 : GL (Fin 2) (aux_sym_7932 p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1]
    (by simp)

open Classical in
private theorem aux_lem_19431 (t : aux_sym_7932 p) : (aux_sym_159 : GL (Fin 2) (aux_sym_7932 p)) • ((t : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) =
    ((1 - t : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
  simp [aux_sym_159, OnePoint.smul_some_eq_ite, neg_add_eq_sub]

open Classical in
private theorem aux_eq_lem_5055 : (aux_sym_159 : GL (Fin 2) (aux_sym_7932 p)) • (∞ : OnePoint (aux_sym_7932 p)) = ∞ := by
  simp [aux_sym_159, OnePoint.smul_infty_eq_ite]

open Classical in
private theorem aux_lem_6947
    (hinf : X.a (AuxNs6353.auxDef_10022 p m 0 1) • AuxNs6353.aux_sym_8 X 0 1 ∞ = AuxNs6353.aux_sym_8 X 0 1 ∞) :
    (aux_sym_5632 X).aux_sym_1354 aux_sym_159 =
      (aux_sym_5632 X).hom (X.act.hom (AuxNs6353.auxDef_10022 p m 0 1))
          (X.act.aux_sym_6360 (AuxNs6353.auxDef_10022 p m 0 1) Unit) := by
  refine aux_sym_10033.AuxNs4528.aux_eq_lem_763 _ _ fun s => ?_
  induction s using OnePoint.rec with
  | infty => rw [aux_sym_10033.AuxNs4528.aux_eq_lem_2935, aux_eq_lem_5055, aux_sym_10033.AuxNs4528.aux_eq_lem_14799, aux_eq_lem_6962]; exact hinf.symm
  | coe t =>
    rw [aux_sym_10033.AuxNs4528.aux_eq_lem_2935, aux_lem_19431, aux_sym_10033.AuxNs4528.aux_eq_lem_14799, aux_eq_lem_6962, aux_eq_lem_6962]
    exact (AuxNs6353.aux_eq_lem_14765 X zero_ne_one t).symm

open Classical in
private theorem aux_lem_31924
    (hinf : X.a (AuxNs6353.auxDef_10022 p m 0 1) • AuxNs6353.aux_sym_8 X 0 1 ∞ = AuxNs6353.aux_sym_8 X 0 1 ∞) :
    (aux_sym_5632 X).aux_sym_281 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) ((aux_sym_5632 X).aux_sym_347 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) =
      (aux_sym_5632 X).aux_sym_281 ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))
          ((aux_sym_5632 X).aux_sym_347 ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) := by
  have e := aux_lem_6947 X hinf
  have aux_sym_1305 : (aux_sym_159 (p := p)) • ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
    rw [aux_lem_19431, sub_zero]
  have ms := (aux_sym_10033.AuxNs4528.aux_eq_lem_14563 (aux_sym_5632 X) (aux_sym_5632 X) ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))
    ((aux_sym_5632 X).aux_sym_347 ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) (aux_sym_159 (p := p))).2.2
  have fib : (aux_sym_5632 X).aux_sym_347 ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) =
      aux_sym_3844.aux_decl_926 (X.act.hom (AuxNs6353.auxDef_10022 p m 0 1)) (X.act.aux_sym_6360 (AuxNs6353.auxDef_10022 p m 0 1) Unit)
        ((aux_sym_5632 X).aux_sym_347 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) := by
    rw [← aux_sym_10033.AuxNs4528.aux_eq_lem_14799, ← e, aux_sym_10033.AuxNs4528.aux_eq_lem_2935, aux_sym_1305]
  rw [aux_sym_1305, e] at ms
  have key : aux_sym_10033.AuxNs4528.aux_sym_281 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))
      (aux_sym_3844.aux_decl_926 (X.act.hom (AuxNs6353.auxDef_10022 p m 0 1)) (X.act.aux_sym_6360 (AuxNs6353.auxDef_10022 p m 0 1) Unit)
        ((aux_sym_5632 X).aux_sym_347 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))))
      ((aux_sym_5632 X).hom (X.act.hom (AuxNs6353.auxDef_10022 p m 0 1))
          (X.act.aux_sym_6360 (AuxNs6353.auxDef_10022 p m 0 1) Unit)) =
      (aux_sym_5632 X).aux_sym_281 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) ((aux_sym_5632 X).aux_sym_347 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) :=
    aux_sym_10033.AuxNs4528.aux_eq_lem_3652 _ _ _ _ _
  rw [← fib] at key
  exact key.symm.trans ms

omit [Fact p.Prime] in
private theorem zmod_eq_lem_70 : aux_sym_251 (aux_sym_253 1 : aux_sym_7019 p m) ⊓ aux_sym_251 ((p : ZMod (p ^ (m + 1))) • aux_sym_253 0) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro
      (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h1 := congrArg (fun v : aux_sym_7019 p m => v 1) hd
  simp at h1
  simp [← h1]

omit [Fact p.Prime] in
private theorem zmod_eq_lem_110 : aux_sym_251 (aux_sym_253 1 : aux_sym_7019 p m) ⊓ aux_sym_251
    ((p : ZMod (p ^ (m + 1))) • (aux_sym_253 0 + aux_sym_253 1)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro
      (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h0 := congrArg (fun v : aux_sym_7019 p m => v 0) hd
  simp at h0
  rw [← hd, smul_smul, h0, zero_smul]

omit [Fact p.Prime] in
private theorem zmod_lem_53 : aux_sym_251 (aux_sym_253 1 : aux_sym_7019 p m) ⊔ aux_sym_251 ((p : ZMod (p ^ (m + 1))) • (aux_sym_253 0 + aux_sym_253 1)) =
    aux_sym_251 (aux_sym_253 1 : aux_sym_7019 p m) ⊔ aux_sym_251 ((p : ZMod (p ^ (m + 1))) • aux_sym_253 0) := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup.2 ?_)
  · exact ⟨(p : ZMod (p ^ (m + 1))) • aux_sym_253 1,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      (p : ZMod (p ^ (m + 1))) • aux_sym_253 0, Submodule.mem_span_singleton_self _, by
        rw [smul_add, add_comm]⟩
  · exact ⟨-((p : ZMod (p ^ (m + 1))) • aux_sym_253 1), Submodule.neg_mem _ (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _)), (p : ZMod (p ^ (m + 1))) • (aux_sym_253 0 + aux_sym_253 1),
      Submodule.mem_span_singleton_self _, by rw [smul_add]; abel⟩

theorem eq_of_zmod_lem_295
    (hinf : AuxNs6353.aux_sym_8 X 0 1 ∞ = X.ζ (aux_sym_251 (aux_sym_253 1)) ⊞₂ X.ζ
        (aux_sym_251 ((p : ZMod (p ^ (m + 1))) • aux_sym_253 0))) :
    X.a (AuxNs6353.auxDef_10022 p m 0 1) • AuxNs6353.aux_sym_8 X 0 1 ∞ = AuxNs6353.aux_sym_8 X 0 1 ∞ := by
  have fg := fun v : aux_sym_7019 p m => (Or.inl (Submodule.fg_span_singleton v) : AuxNs3625 (aux_sym_251 v))
  rw [hinf, AuxNs723.aux_sym_7451, X.aux_eq_lem_3935 _ (fg _), X.aux_eq_lem_3935 _ (fg _), aux_eq_lem_11027, aux_eq_lem_11027, map_smul,
    AuxNs6353.aux_eq_lem_5985 zero_ne_one, AuxNs6353.aux_eq_lem_1162 zero_ne_one]
  have neg : aux_sym_251 (-aux_sym_253 1 : aux_sym_7019 p m) = aux_sym_251 (aux_sym_253 1) := by
    rw [← neg_one_smul (ZMod (p ^ (m + 1))) (aux_sym_253 1 : aux_sym_7019 p m)]
    exact Submodule.span_singleton_smul_eq isUnit_one.neg _
  rw [neg, X.aux_sym_8186.mod _ _ (fg _) (fg _), X.aux_sym_8186.mod _ _ (fg _) (fg _), zmod_eq_lem_70, zmod_eq_lem_110,
      zmod_lem_53]

theorem le_of_zmod_lem_39
    (hinf : AuxNs6353.aux_sym_8 X 0 1 ∞ = X.ζ (aux_sym_251 (aux_sym_253 1)) ⊞₂ X.ζ (aux_sym_251 ((p : ZMod (p ^ (m + 1))) • aux_sym_253 0)))
    (hsum : aux_sym_6129 (X.aux_sym_1545 0).up (AuxNs6353.aux_sym_8 X 0 1 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) +
      aux_sym_6129 (X.aux_sym_1545 0).aux_sym_9054 (AuxNs6353.aux_sym_8 X 0 1 ∞) ≤ κ)
    (hgen : ∃ a b : aux_sym_7932 p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ aux_sym_2804 (aux_sym_5632 X) ^ 2 - aux_sym_6129 (AuxNs6353.aux_sym_8 X 0 1 (a : aux_sym_7932 p))
          (AuxNs6353.aux_sym_8 X 0 1 (b : aux_sym_7932 p))) :
    (aux_sym_5632 X).AuxNs1207 ∧ (aux_sym_5632 X).aux_sym_92 ≤ κ ∧
      ∀ t : aux_sym_7932 p, aux_sym_2804 (aux_sym_5632 X) ^ 2 ≤ (aux_sym_5632 X).aux_sym_281 (t : aux_sym_7932 p) ((aux_sym_5632 X).aux_sym_347 (t : aux_sym_7932 p)) := by
  have aux_sym_4448 := aux_le_lem_606 X hgen
  refine ⟨(aux_lem_17755 p (auxDef_8627 p) (aux_sym_8347 (X.aux_sym_1545 0).up (AuxNs6353.AuxNs3026 X 0 1 1) (X.aux_sym_1545 0).aux_sym_9054)).fin,
    aux_le_lem_2988 X hsum, fun t => ?_⟩
  by_cases h0 : t = 0
  · subst h0
    rw [aux_lem_31924 X (eq_of_zmod_lem_295 X hinf)]
    exact aux_le_lem_5989 X hsum aux_sym_4448
  by_cases h1 : t = 1
  · subst h1
    exact aux_le_lem_5989 X hsum aux_sym_4448
  exact aux_le_lem_1000 X t h0 h1

end Omega
end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209.AuxNs2044

end

end
