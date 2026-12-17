module
public import Proofs.WittVector.WittNumberFieldPlaceDefs2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_286
open aux_sym_4249 MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.AuxNs5246
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)

namespace aux_sym_8613
variable {Φ : Type} {s m : ℕ}

def aux_sym_6013 : Φ ⊕ optionDef_101 s m → aux_sym_384 (fun _ : AuxStruct14 Φ s => m + 1)
  | .inl g => ⟨(.inl (some g), 0), Nat.succ_pos m⟩
  | .inr (.inl (o, j)) => ⟨(.inr (.inl o), j), j.2⟩
  | .inr (.inr i) => ⟨(.inr (.inr i), 0), Nat.succ_pos m⟩

def auxDef_5758 : aux_sym_384 (fun _ : AuxStruct14 Φ s => m + 1) := ⟨(.inl none, 0), Nat.succ_pos m⟩

def aux_sym_8158 (p : ℕ) (v : aux_sym_384 (fun _ : AuxStruct14 Φ s => m + 1)) : ℕ := p ^ v.1.2

def aux_sym_7374 {K : Type} [CommRing K] (N : ℕ) (R : MvPolynomial (Φ ⊕ optionDef_101 s m) K) :
    AuxStruct4 K (fun _ : AuxStruct14 Φ s => m + 1) :=
  ∑ b ∈ R.support, monomial (Finsupp.mapDomain aux_sym_6013 b +
    Finsupp.single auxDef_5758 (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ optionDef_101 s m → ℕ) b)) (R.coeff b)

theorem aux_eq_lem_14175 (p : ℕ) [Fact p.Prime] (a : aux_sym_87 (fun _ : AuxStruct14 Φ s => m + 1)) :
    aux_sym_377 p (1 : AuxStruct14 Φ s → ℝ) a = (Finsupp.weight (aux_sym_8158 p) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div, aux_sym_8158, aux_sym_3308, Pi.one_apply,
    one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

theorem aux_eq_lem_3761 (p : ℕ) (x : Φ ⊕ optionDef_101 s m) :
    aux_sym_8158 p (aux_sym_6013 x) = (Sum.elim 1 (aux_sym_1565 p) : Φ ⊕ optionDef_101 s m → ℕ) x := by
  rcases x with g | ⟨o, j⟩ | i <;> simp [aux_sym_8158, aux_sym_6013, aux_sym_1565]

theorem finsupp_lem_72 (p : ℕ) (b : Φ ⊕ optionDef_101 s m →₀ ℕ) :
    Finsupp.weight (Sum.elim 1 (aux_sym_1565 p) : Φ ⊕ optionDef_101 s m → ℕ) b =
      Finsupp.weight (Sum.elim 1 0 : Φ ⊕ optionDef_101 s m → ℕ) b +
        Finsupp.weight (Sum.elim 0 (aux_sym_1565 p) : Φ ⊕ optionDef_101 s m → ℕ) b := by
  simp only [Finsupp.weight_apply]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun x _ => ?_
  rcases x with g | x <;> simp

theorem finsupp_lem_65 (p : ℕ) (b : Φ ⊕ optionDef_101 s m →₀ ℕ) (n : ℕ) :
    Finsupp.weight (aux_sym_8158 p) (Finsupp.mapDomain aux_sym_6013 b + Finsupp.single auxDef_5758 n) =
      Finsupp.weight (Sum.elim 1 (aux_sym_1565 p) : Φ ⊕ optionDef_101 s m → ℕ) b + n := by
  rw [map_add, Finsupp.weight_single, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun i c => c • aux_sym_8158 p i) (fun _ => zero_smul ℕ _)
      (fun _ _ _ => add_smul _ _ _)]
  simp only [aux_eq_lem_3761]
  simp [aux_sym_8158, auxDef_5758]

theorem mem_of_mvpoly_prime_lem_8 (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] (D k : ℕ)
    (R : MvPolynomial (Φ ⊕ optionDef_101 s m) K) (hD : aux_sym_6310.AuxNs5760 (Sum.elim 1 0) (D * p ^ m) R)
    (hk : aux_sym_6310.AuxNs5760 (Sum.elim 0 (aux_sym_1565 p)) (k * p ^ m) R) :
    aux_sym_7374 (D * p ^ m) R ∈ submoduleDef_45 p (fun _ : AuxStruct14 Φ s => m + 1) K 1 (D + k : ℕ) := by
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [submoduleDef_45, mem_restrictSupport_iff]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha)), Set.mem_setOf_eq, aux_eq_lem_14175,
    finsupp_lem_65, finsupp_lem_72]
  have h1 := hD b hb
  have h2 := hk b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [div_le_iff₀ hp]
  have : Finsupp.weight (Sum.elim 1 0 : Φ ⊕ optionDef_101 s m → ℕ) b +
      Finsupp.weight (Sum.elim 0 (aux_sym_1565 p) : Φ ⊕ optionDef_101 s m → ℕ) b +
      (D * p ^ m - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ optionDef_101 s m → ℕ) b) ≤ (D + k) * p ^ m := by
    rw [add_mul]; omega
  exact_mod_cast this

theorem aeval_of_mvpoly_lem_16 {K S : Type} [CommRing K] [CommRing S] [Algebra K S] (N : ℕ)
    (R : MvPolynomial (Φ ⊕ optionDef_101 s m) K) (hN : aux_sym_6310.AuxNs5760 (Sum.elim 1 0) N R)
    (Z : aux_sym_384 (fun _ : AuxStruct14 Φ s => m + 1) → S) (y : Φ ⊕ optionDef_101 s m → S) (a : S) (ha : a * Z auxDef_5758 = 1)
    (hg : ∀ g, y (.inl g) = a * Z (aux_sym_6013 (.inl g))) (hl : ∀ x, y (.inr x) = Z (aux_sym_6013 (.inr x))) :
    a ^ N * aeval Z (aux_sym_7374 N R) = aeval y R := by
  conv_rhs => rw [R.as_sum]
  rw [aux_sym_7374, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hle := hN b hb
  have hy : ∀ x, y x = a ^ ((Sum.elim 1 0 : Φ ⊕ optionDef_101 s m → ℕ) x) * Z (aux_sym_6013 x) := by
    rintro (g | x) <;> simp [hg, hl]
  have aux_sym_8200 : (b.prod fun x k => y x ^ k) =
      a ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ optionDef_101 s m → ℕ) b * b.prod fun x k => Z (aux_sym_6013 x) ^ k := by
    simp only [hy, mul_pow, Finsupp.prod_mul, ← pow_mul, Finsupp.weight_apply, smul_eq_mul]
    congr 1
    rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod]
    exact Finset.prod_congr rfl fun x _ => by rw [mul_comm]
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (h := fun i k => Z i ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index (h := fun i k => Z i ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i k => Z i ^ k) (pow_zero _), aux_sym_8200]
  have hsplit : a ^ N * Z auxDef_5758 ^ (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ optionDef_101 s m → ℕ) b) =
      a ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ optionDef_101 s m → ℕ) b := by
    calc _ = a ^ (Finsupp.weight (Sum.elim 1 0 : Φ ⊕ optionDef_101 s m → ℕ) b +
          (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ optionDef_101 s m → ℕ) b)) *
          Z auxDef_5758 ^ (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ optionDef_101 s m → ℕ) b) := by
          rw [Nat.add_sub_cancel' hle]
      _ = _ := by rw [pow_add, mul_assoc, ← mul_pow, ha, one_pow, mul_one]
  calc _ = algebraMap K S (R.coeff b) * (a ^ N * Z auxDef_5758 ^
        (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ optionDef_101 s m → ℕ) b)) *
        b.prod fun x k => Z (aux_sym_6013 x) ^ k := by ring
    _ = _ := by rw [hsplit]; ring

end aux_sym_8613

open aux_sym_8613 in
theorem aux_lem_22627 : wittMvpolyIdealDef_8 := by
  unfold wittMvpolyIdealDef_8
  intro γ Φ B _ s 𝓜 I hM p _ c hc 𝒜 _ _ g ρ M hU l m D k Q κ h_step_51169
  obtain ⟨R₀, hD, hk, hR₀⟩ := h_step_51169
  refine ⟨aux_sym_7374 (D * p ^ m) R₀, mem_of_mvpoly_prime_lem_8 p D k R₀ hD hk, ?_⟩
  unfold aux_sym_371.AuxNs781
  intro S _ _ T Θ v u c' hdl hW h_step_16731
  obtain ⟨hfr, aux_sym_5102, h_step_22666, huniv⟩ := hU
  let τ : WittVector p (aux_sym_1256.aux_sym_7932 p) →+* WittVector p S := WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) S)
  have h_step_32556 : AuxNs1139 I (τ ∘ c) := fun q hq => by
    have h := MvPolynomial.comp_aeval_apply (f := c) τ.toIntAlgHom q
    rw [hc q hq, map_zero] at h
    exact h.symm
  obtain ⟨χ₀, h_step_48452, h_step_18204⟩ := huniv (WittVector p S) τ T Θ v hdl hW h_step_16731
  obtain ⟨-, hinv, hT, -, -⟩ := hM (WittVector p S) (τ ∘ c) T Θ v h_step_32556 hdl hW h_step_16731
  let χ : 𝒜 →+* TruncatedWittVector p (m + 1) S := (WittVector.truncate (m + 1)).comp χ₀
  have hχ : ∀ f, χ (M.gen f) = WittVector.truncate (m + 1) (v f) := fun f => by
    simp only [χ, RingHom.comp_apply, h_step_18204]
  have hR := hR₀ S χ (u κ.side : WittVector p S) (fun i => κ.aux_sym_8097 𝓜 v u (.inr (.inl (some i))))
    (fun i => (κ.aux_sym_8097 𝓜 v u (.inr (.inr i))).coeff 0)
    (fun a => by simp only [χ, RingHom.comp_apply, h_step_48452, RingHom.id_apply]; rfl)
    ((u κ.side).isUnit.map WittVector.constantCoeff)
    (fun i => by
      simp only [aux_sym_371.aux_sym_8097, Sum.elim_inr, Sum.elim_inl, Option.elim]
      rw [← WittVector.mul_coeff_zero]
      have h : v (𝓜.inv (𝓜.fr κ.frame i)) *
          ((u κ.side ^ (κ.e i + κ.ε) : (WittVector p S)ˣ) : WittVector p S) *
          (v (𝓜.fr κ.frame i) * ((u κ.side ^ (-κ.e i) : (WittVector p S)ˣ) : WittVector p S)) =
          ((u κ.side : WittVector p S) ^ κ.ε) := by
        calc _ = (v (𝓜.fr κ.frame i) * v (𝓜.inv (𝓜.fr κ.frame i))) *
              ((u κ.side ^ (κ.e i + κ.ε) * u κ.side ^ (-κ.e i) : (WittVector p S)ˣ) : WittVector p S) := by
              rw [Units.val_mul]; ring
          _ = _ := by
              rw [hinv, one_mul, ← zpow_add, show κ.e i + κ.ε + -κ.e i = (κ.ε : ℤ) by ring, zpow_natCast,
                Units.val_pow_eq_pow_val]
      rw [h, ← WittVector.constantCoeff_apply, map_pow, WittVector.constantCoeff_apply])
    (fun i => by
      rw [hfr, hχ, ← map_pow, ← map_mul]
      congr 1
      simp only [aux_sym_371.aux_sym_8097, Sum.elim_inr, Sum.elim_inl, Option.elim]
      have h : (u κ.side : WittVector p S) ^ (κ.e i).toNat *
          ((u κ.side ^ (-κ.e i) : (WittVector p S)ˣ) : WittVector p S) =
          (u κ.side : WittVector p S) ^ (-κ.e i).toNat := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
          ← zpow_natCast (n := (-κ.e i).toNat), ← zpow_add]
        congr 2
        omega
      rw [← h]; ring)
  have aux_sym_398 : ev (aux_sym_1256.aux_sym_7932 p) _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q = ev (aux_sym_1256.aux_sym_7932 p) _ T Q := by
    simp only [ev]
    refine congrArg (fun F => aeval F Q) (funext fun w => ?_)
    rw [hfr, aux_sym_5102, hχ, hT]
    have h := TruncatedWittVector.coeff_out (WittVector.truncate (m + 1) (T w.1.1)) ⟨w.1.2, w.2⟩
    rw [WittVector.coeff_truncate] at h
    exact h
  have hph : (χ (M.aux_decl_26 κ.frame)).coeff 0 = (v (𝓜.aux_sym_4184 κ.frame)).coeff 0 := by
    rw [h_step_22666, hχ, WittVector.coeff_truncate, Fin.val_zero]
  rw [aux_sym_398, hph] at hR
  have htop : (v κ.top).coeff 0 * (v (𝓜.inv κ.top)).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, hinv, WittVector.one_coeff_zero]
  have heval := aeval_of_mvpoly_lem_16 (D * p ^ m) R₀ hD (fun w => (κ.aux_sym_8097 𝓜 v u w.1.1).coeff w.1.2)
    (Sum.elim (fun a => (χ (M.gen a)).coeff 0) (wittCoeffDef_9 p (u κ.side : WittVector p S)
      (fun i => κ.aux_sym_8097 𝓜 v u (.inr (.inl (some i)))) fun i => (κ.aux_sym_8097 𝓜 v u (.inr (.inr i))).coeff 0))
    ((v κ.top).coeff 0)
    (by simp only [auxDef_5758, aux_sym_371.aux_sym_8097, Sum.elim_inl, Option.elim, one_mul]; exact htop)
    (fun f => by
      simp only [Sum.elim_inl, hχ, aux_sym_6013, aux_sym_371.aux_sym_8097, Option.elim]
      rw [WittVector.coeff_truncate, Fin.val_zero, WittVector.mul_coeff_zero, mul_left_comm, htop, mul_one])
    (by rintro (⟨_ | i, j⟩ | i) <;> rfl)
  have h_step_27764 : (u κ.side : WittVector p S).coeff 0 * (((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 =
      1 := by
    rw [← WittVector.mul_coeff_zero, Units.mul_inv, WittVector.one_coeff_zero]
  have hg0 : (κ.aux_sym_5421 𝓜 l D v u).coeff 0 = (v (𝓜.aux_sym_4184 κ.frame)).coeff 0 ^ l * (v κ.top).coeff 0 ^ D *
      (((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 ^ κ.N := by
    simp only [aux_sym_371.aux_sym_5421, Units.val_pow_eq_pow_val, ← WittVector.constantCoeff_apply, map_mul, map_pow]
  change _ = _ * aeval (fun w => (κ.aux_sym_8097 𝓜 v u w.1.1).coeff w.1.2) (aux_sym_7374 (D * p ^ m) R₀)
  rw [Nat.add_sub_cancel, hg0]
  have h1 : ((((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m *
      ((u κ.side : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m = 1 := by
    rw [← mul_pow, ← mul_pow, mul_comm, h_step_27764, one_pow, one_pow]
  calc _ = ((((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m *
        (((u κ.side : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m * ev (aux_sym_1256.aux_sym_7932 p) _ T Q) := by
        rw [← mul_assoc, h1, one_mul]
    _ = _ := by
        rw [← pow_mul ((u κ.side : WittVector p S).coeff 0), hR, ← heval]
        simp only [pow_mul]
        ring

end aux_sym_5167.V.aux_sym_286
