import Proofs.NumberField.NumberFieldMvpolyPolyDefs3

namespace AuxNs4304.AuxNs108

open AuxNs2092.K aux_sym_1701 Matrix SchemeGaloisNs NumberField Height Module AuxNs3983 AuxNs98 aux_sym_5167.aux_sym_6953.AuxNs108

namespace AuxNs2482

variable {g k G : ℕ} {Γ : Subgroup (RingAut ℂ)}

def auxDef_5521 {g k : ℕ} (X : AuxNs3983 g k Γ) (σ : Γ) : AddSubgroup (V (Fin g) × V (Fin g)) :=
  AddSubgroup.ofSub {q | X.auxDef_8468 σ q.1 q.2}
    (let ⟨a', h⟩ := aux_sym_1309 aux_sym_4753 g k Γ X σ 0; ⟨(0, a'), h⟩)
    fun x hx y hy => by
      change X.auxDef_8468 σ (x + -y).1 (x + -y).2
      simp only [← sub_eq_add_neg]
      exact aux_sym_8330 aux_sym_4753 (aux_sym_1309 aux_sym_4753) (aux_sym_10546 aux_sym_4753) g k Γ X σ _ _ _ _ hx hy

theorem aux_iff_lem_400 {X : AuxNs3983 g k Γ} {σ : Γ} {q : V (Fin g) × V (Fin g)} :
    q ∈ auxDef_5521 X σ ↔ X.auxDef_8468 σ q.1 q.2 :=
  Iff.rfl

theorem aux_ne_zero_lem_15 (X : AuxNs3983 g k Γ) (a : aux_sym_9092 (Fin g)) :
    ∃ m : ℕ, m ≠ 0 ∧ m • (a : aux_sym_9092 (Fin g) ⧸ X.lattice) = 0 := by
  obtain ⟨m, m₀, hm⟩ := AuxNs4764.aux_lem_29426 a
  refine ⟨k * m, mul_ne_zero X.ne_zero m₀, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mul_smul]
  exact X.exponent _ hm

variable {X : AuxNs3983 g k Γ} {W : AuxNs3983 G 1 Γ} {ψ : Fin 8 → Hom X W} {χ : Hom W X} {i₀ : Fin 8}

theorem aux_mem_lem_1304 (χ : Hom W X) {x : V (Fin G)} (h : x ∈ W.auxDef_170) : χ.real x ∈ X.auxDef_170 := by
  obtain ⟨a, ha, rfl⟩ := (AuxNs3983.aux_iff_lem_123 (X := W)).1 h
  exact (AuxNs3983.aux_iff_lem_123 (X := X)).2 ⟨χ.aux_sym_1762 a, χ.lattice a ha, (χ.fld_2614 a).symm⟩

theorem sum_lem_217 (σ : Γ) (a : Fin 8 → aux_sym_9092 (Fin g))
    (h : ∀ i, X.action σ (a i : aux_sym_9092 (Fin g) ⧸ X.lattice) = a i) :
    W.action σ ((∑ i, (ψ i).aux_sym_1762 (a i) : aux_sym_9092 (Fin G)) : aux_sym_9092 (Fin G) ⧸ W.lattice) =
      (∑ i, (ψ i).aux_sym_1762 (a i) : aux_sym_9092 (Fin G)) := by
  rw [QuotientAddGroup.mk_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => (ψ i).action σ _ _ (h i)


theorem aux_lem_20023 (hs : AuxNs3724 ψ χ i₀) (σ : Γ) {b b' : V (Fin G)} (h : W.auxDef_8468 σ b b') :
    X.auxDef_8468 σ (χ.real b) (χ.real b') := by
  obtain ⟨d, -, hd⟩ := hs.scalar
  obtain ⟨a, rfl⟩ := hs.real b
  choose a' ha' using fun i => aux_sym_1309 aux_sym_4753 _ _ _ X σ (a i)
  have un := aux_sym_10546 aux_sym_4753
  have hW : W.auxDef_8468 σ (∑ i, (ψ i).real (a i)) (∑ i, (ψ i).real (a' i)) := by
    have := aux_iff_lem_400.1 (sum_mem fun i _ =>
      aux_iff_lem_400.2 (AuxNs4722.aux_lem_30613 (hs.embedding i) (ha' i)) :
        ∑ i, ((ψ i).real (a i), (ψ i).real (a' i)) ∈ auxDef_5521 W σ)
    simpa [Prod.fst_sum, Prod.snd_sum] using this
  have hX : X.auxDef_8468 σ (∑ i, d i • a i) (∑ i, d i • a' i) := by
    have := aux_iff_lem_400.1 (sum_mem fun i _ => zsmul_mem (aux_iff_lem_400.2 (ha' i)) (d i) :
        ∑ i, d i • (a i, a' i) ∈ auxDef_5521 X σ)
    simpa [Prod.fst_sum, Prod.snd_sum] using this
  have e : ∀ c : Fin 8 → V (Fin g), χ.real (∑ i, (ψ i).real (c i)) = ∑ i, d i • c i := fun c => by
    simp [map_sum, hd]
  have hp := aux_mem_lem_1304 χ (((un _ _ _ W σ).1 _ _ _ _ hW (by rw [sub_self]; exact zero_mem _)).1 h)
  rw [map_sub, e] at hp
  rw [e]
  exact ((un _ _ _ X σ).1 _ _ _ _ hX (by rw [sub_self]; exact zero_mem _)).2 hp

theorem of_ring_hom_complex_lem_57 (hs : AuxNs3724 ψ χ i₀) {e : aux_sym_4014 →+* ℂ} (h : ringHomSubgroupComplexDef_6 X e) : ringHomSubgroupComplexDef_6 W e := by
  intro n n₀
  let v : Bool × Fin G → aux_sym_9092 (Fin G) := fun t =>
    if t.1 then (Pi.single t.2 (n : ℚ)⁻¹, 0) else (0, Pi.single t.2 (n : ℚ)⁻¹)
  choose a ha using fun t => hs.aux_sym_1762 (v t)
  choose m m₀ hm using fun q : (Bool × Fin G) × Fin 8 => aux_ne_zero_lem_15 X (a q.1 q.2)
  obtain ⟨Z, aux_sym_5944⟩ := h (∏ q, m q) (Finset.prod_ne_zero_iff.2 fun q _ => m₀ q)
  refine ⟨Z, fun σ hσ y hy => ?_⟩
  have fix : ∀ t, W.action σ (v t : aux_sym_9092 (Fin G) ⧸ W.lattice) = v t := fun t => by
    rw [ha t]
    refine sum_lem_217 σ _ fun i => aux_sym_5944 σ hσ _ ?_
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ (t, i))
    rw [hc, mul_comm, mul_smul, hm, smul_zero]
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨l, hl⟩ := AuxNs4764.aux_iff_lem_550.1
    (W.le ((QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_nsmul]; exact hy)))
  have n₁ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  have hc : c = ∑ t, (if t.1 then l.1 t.2 else l.2 t.2) • v t := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have := congrFun (congrArg Prod.fst hl) i
      rw [Prod.smul_fst, Pi.smul_apply, nsmul_eq_mul] at this
      dsimp only at this
      simp [v, Fintype.sum_prod_type, Finset.sum_apply, Prod.fst_sum, Pi.single_apply, ← this]
      field_simp
    · have := congrFun (congrArg Prod.snd hl) i
      rw [Prod.smul_snd, Pi.smul_apply, nsmul_eq_mul] at this
      dsimp only at this
      simp [v, Fintype.sum_prod_type, Finset.sum_apply, Prod.snd_sum, Pi.single_apply, ← this]
      field_simp
  rw [hc, QuotientAddGroup.mk_sum, map_sum]
  simp only [QuotientAddGroup.mk_zsmul, map_zsmul, fix]

theorem of_prime_lem_62 (hs : AuxNs3724 ψ χ i₀) {σ : Γ} {p : ℕ} (hp : p.Prime) (h : X.auxDef_9319 σ p) :
    W.auxDef_9319 σ p := by
  intro n y hn hy
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a, rfl⟩ := hs.aux_sym_1762 c
  choose m m₀ hm using fun i => aux_ne_zero_lem_15 X (a i)
  set M := ∏ i, m i
  have hM : ∀ i, M • (a i : aux_sym_9092 (Fin g) ⧸ X.lattice) = 0 := fun i => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    rw [show M = m i * c from hc, mul_comm, mul_smul, hm, smul_zero]
  have M₀ : M ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => m₀ i
  have n₀ : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  set u := (p ^ M.factorization p) ^ n.totient
  have hu : u • ((∑ i, (ψ i).aux_sym_1762 (a i) : aux_sym_9092 (Fin G)) : aux_sym_9092 (Fin G) ⧸ W.lattice) =
      (∑ i, (ψ i).aux_sym_1762 (a i) : aux_sym_9092 (Fin G)) :=
    (nsmul_eq_nsmul_iff_modEq.2 ((Nat.ModEq.pow_totient (Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hn))).of_dvd (addOrderOf_dvd_of_nsmul_eq_zero hy))).trans (one_nsmul _)
  have fix : ∀ i, X.action σ ((u • a i : aux_sym_9092 (Fin g)) : aux_sym_9092 (Fin g) ⧸ X.lattice) = (u • a i : aux_sym_9092 (Fin g)) := by
    intro i
    refine h (M / p ^ M.factorization p) _ ((Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_ordCompl hp M₀)) ?_
    obtain ⟨r, hr⟩ : p ^ M.factorization p ∣ u := dvd_pow_self _ (Nat.totient_pos.2 (Nat.pos_of_ne_zero n₀)).ne'
    have hu' : M / p ^ M.factorization p * u = r * M := by
      calc M / p ^ M.factorization p * u = r * (p ^ M.factorization p * (M / p ^ M.factorization p)) := by
            rw [hr]; ring
        _ = r * M := by rw [Nat.ordProj_mul_ordCompl_eq_self]
    rw [QuotientAddGroup.mk_nsmul, ← mul_smul, hu', mul_smul, hM, smul_zero]
  have e : (u • ∑ i, (ψ i).aux_sym_1762 (a i) : aux_sym_9092 (Fin G)) = ∑ i, (ψ i).aux_sym_1762 (u • a i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (map_nsmul _ _ _).symm
  rw [← hu, ← QuotientAddGroup.mk_nsmul, e, sum_lem_217 σ _ fix]

end AuxNs2482

theorem aux_sym_5385 : AuxNs2482 := fun _ _ _ _ _ _ _ _ _ hs =>
  ⟨fun _ => AuxNs2482.of_ring_hom_complex_lem_57 hs, fun _ =>
    ⟨fun _ _ => AuxNs2482.aux_lem_20023 hs _, fun _ hp => AuxNs2482.of_prime_lem_62 hs hp⟩⟩

end AuxNs4304.AuxNs108
