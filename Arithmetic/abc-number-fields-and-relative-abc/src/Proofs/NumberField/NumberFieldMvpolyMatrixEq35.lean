import Proofs.WittVector.WittDerivationMvpoly20

section

noncomputable section
namespace aux_sym_5167.One
open aux_sym_5167.V.AuxNs391 Matrix

variable {σ L : Type} [Fintype σ] [DecidableEq σ] [Field L] {s s' r r' : ℕ}

theorem prod_eq_of_matrix_lem_4 {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) L) (t : ι → L) (τ : Fin n → ι)
    (i : Fin (n + 1)) :
    lead (of fun l c => t l * M l c) τ i = (∏ a : Fin i, t (τ (a.castLE i.is_le))) * lead M τ i :=
        det_mul_column _ _

namespace AuxStruct121
variable (κ : AuxStruct121 σ s s' r) (z : AuxNs4590 (σ ⊕ Fin r) s s' r' L)

def auxDef_226 (u : L) (l : σ ⊕ Fin r) : L := if κ.kind = 1 ∧ l = κ.i₀ then u else 1

theorem prod_eq_lem_78 (u : L) {i : ℕ} (h : i ≤ s + r) : ∏ a : Fin i,
    κ.auxDef_226 u (κ.τ (a.castLE h)) = u ^ κ.aux_sym_931 i := by
  rw [aux_sym_931]
  split_ifs with hk
  · rw [Finset.prod_eq_single ⟨_, hk.2⟩ (fun a _ ha => ?_) (by simp), zpow_one]
    exacts [if_pos ⟨hk.1, κ.τ.apply_symm_apply _⟩,
      if_neg fun e : _ ∧ κ.τ _ = _ => ha (Fin.ext (congrArg Fin.val (κ.τ.eq_symm_apply.2 e.2) :))]
  · exact (Finset.prod_eq_one fun a _ => if_neg fun e => hk ⟨e.1, by
      rw [← e.2, Equiv.symm_apply_apply]; exact a.2⟩).trans (zpow_zero u).symm

theorem aux_eq_lem_1193 (u : L) (i : Fin (s + r + 1)) :
    lead (of fun l c => κ.auxDef_226 u l * κ.aux_sym_4531 z l c) κ.τ i = u ^ κ.aux_sym_931 i * κ.auxDef_116 z i := by
  rw [prod_eq_of_matrix_lem_4, prod_eq_lem_78, auxDef_116]

theorem aux_lem_30705 (u : L) (i : Fin (s + r)) (l : σ ⊕ Fin r) :
    aux_sym_14 (of fun l c => κ.auxDef_226 u l * κ.aux_sym_4531 z l c) κ.τ i l =
      u ^ κ.aux_sym_931 i * κ.auxDef_226 u l * aux_sym_14 (κ.aux_sym_4531 z) κ.τ i l := by
  rw [aux_sym_14, prod_eq_of_matrix_lem_4, ← κ.prod_eq_lem_78 u i.2.le]
  refine congrArg (· * _) ((Fin.prod_univ_castSucc (n := i) _).trans (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun a _ => congrArg _
        (Function.update_of_ne (Fin.ne_of_val_ne a.2.ne) _ _)) ?_))
  exact congrArg _ (Function.update_self i l κ.τ)

theorem prod_eq_lem_142 (w : AbsoluteValue L ℝ) (ε : Fin s ≃ σ) (he : κ.kind = 1 → w (κ.e κ.i₀) = 1)
    (hV : ∀ a b, z.x (.inl (ε b)) * z.V (.inl (ε b)) a = if a = b then 1 else 0) :
    w (κ.auxDef_116 z (Fin.last _)) * w (∏ i, z.x (.inl i)) = 1 := by
  let col : Matrix (σ ⊕ Fin r) (Fin (s + r)) L :=
      of fun l => Fin.append (z.V l) fun j => if l = .inr j then 1 else 0
  let f : σ ⊕ Fin r → L := fun l => if κ.kind = 1 ∧ l ≠ κ.i₀ then κ.e κ.i₀ else 1
  let τ₀ : Fin (s + r) ≃ σ ⊕ Fin r := finSumFinEquiv.symm.trans (ε.sumCongr (Equiv.refl _))
  have h₁ : κ.auxDef_116 z (Fin.last _) = (of fun i c => f (κ.τ i) * col.submatrix κ.τ id i c).det :=
    det_eq_of_forall_row_eq_smul_add_const
        (fun i => if κ.kind = 1 ∧ κ.τ i ≠ κ.i₀ then -κ.e (κ.τ i) else 0) (κ.τ.symm κ.i₀)
      (by simp) fun i c => by
        change κ.aux_sym_4531 z (κ.τ i) c = _
        simp only [aux_sym_4531, f, col, of_apply, submatrix_apply, Equiv.apply_symm_apply, ne_eq,
            not_true, and_false, if_false, id]
        split_ifs <;> ring
  have h₂ : col.submatrix κ.τ id = (col.submatrix τ₀ id).submatrix (κ.τ.trans τ₀.symm) id := by
    ext i c
    simp
  have h₃ : (col.submatrix τ₀ id).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (of fun b a => z.V (.inl (ε b)) a) 0 (of fun j a => z.V (.inr j) a) 1 := by
    ext (i | i) (j | j) <;> simp [col, τ₀, one_apply]
  have h₄ : (∏ b, z.x (.inl (ε b))) * (of fun b a => z.V (.inl (ε b)) a).det = 1 := by
    rw [← det_mul_column, ← det_one (n := Fin s)]
    exact congrArg det (Matrix.ext fun b a => (hV a b).trans (by simp [one_apply, eq_comm]))
  have h₅ : w (∏ i, f (κ.τ i)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [f]
    split_ifs with h
    exacts [he h.1, map_one w]
  rw [h₁, det_mul_column, h₂, det_permute, ← det_submatrix_equiv_self finSumFinEquiv, h₃,
      det_fromBlocks_zero₁₂, det_one,
    mul_one, map_mul, map_mul, h₅, one_mul, mul_assoc, ← map_mul, ← ε.prod_comp,
        mul_comm (det _), h₄]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (κ.τ.trans τ₀.symm)) with h | h <;> simp [h]

theorem aux_lem_14067 (h : κ.aux_sym_363 z ≠ 0) (a : Fin r') : ∃ c : Fin s' → L,
    (∀ j, z.ν (κ.B j) a + ∑ k, z.A (κ.B j) k * c k = 0) ∧ ∀ l,
      lead (of fun l' => Fin.snoc (α := fun _ => L) (z.A l') (z.ν l' a))
          (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l)
        (Fin.last _) = κ.aux_sym_363 z * (z.ν l a + ∑ k, z.A l k * c k) := by
  let M : Matrix (σ ⊕ Fin r) (Fin (s' + 1)) L :=
      of fun l' => Fin.snoc (α := fun _ => L) (z.A l') (z.ν l' a)
  have base : lead M (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B κ.i₀) (Fin.last s').castSucc =
      κ.aux_sym_363 z :=
    congrArg det (Matrix.ext fun i k : Fin s' => by
      change M (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B κ.i₀ i.castSucc) k.castSucc = _
      simp [M])
  obtain ⟨c, c₁, c₂, c₃⟩ := sum_eq_zero_lem_26 M _ _ (base ▸ h)
  have sum : ∀ l, ∑ k, M l k * c k = z.ν l a + ∑ k, z.A l k * c k.castSucc := fun l => by
    simp [M, Fin.sum_univ_castSucc, c₁, add_comm]
  refine ⟨fun k => c k.castSucc, fun j => ?_, fun l => ?_⟩
  · rw [← sum, ← c₃ j.castSucc (Fin.castSucc_lt_last j), Fin.snoc_castSucc]
  · rw [← sum, ← base, ← aux_sym_4906 M _ _ c₁ c₂ c₃ l, aux_sym_14, Fin.update_snoc_last]
    rfl
end AuxStruct121

theorem aux_lem_18932 (w : AbsoluteValue L ℝ) (aux_sym_6518 : AuxStruct121 σ s s' r)
    (z : AuxNs4590 (σ ⊕ Fin r) s s' r' L) (ε : Fin s ≃ σ)
    {u lam : L} (u0 : u ≠ 0) (hu : w u ≤ 1) (hl : w lam ≤ 1)
    (hV : ∀ a b, z.x (.inl (ε b)) * z.V (.inl (ε b)) a = if a = b then 1 else 0)
    (hw : if aux_sym_6518.real then w 2 = 2 else IsNonarchimedean w)
    (hk : aux_sym_6518.kind = 1 → w (aux_sym_6518.e aux_sym_6518.i₀) = 1 ∧ ∀ l, w (aux_sym_6518.e l) ≤ 1)
    (hx : ∀ l, w (z.x l / 1 * u ^ (-aux_sym_6518.e l)) ≤ 1 ∧
      w (1 / z.x l * u ^ (aux_sym_6518.e l + if aux_sym_6518.kind = 2 then 1 else 0)) ≤ 1) (hB : aux_sym_6518.aux_sym_363 z ≠ 0)
    (hν : ∀ a (c : Fin s' → L), (∀ j, z.ν (aux_sym_6518.B j) a + ∑ k, z.A (aux_sym_6518.B j) k * c k = 0) →
      ∀ l, w (lam * (z.ν l a + ∑ k, z.A l k * c k)) ≤ 1) :
    ∃ τ, let κ : AuxStruct121 σ s s' r := {aux_sym_6518 with τ := τ}
      (∀ i, κ.auxDef_116 z i ≠ 0) ∧
      (∀ i, w ((κ.aux_sym_201 z i).1 / (κ.aux_sym_201 z i).2.1 * u ^ (κ.aux_sym_201 z i).2.2.1 *
          lam ^ (κ.aux_sym_201 z i).2.2.2) ≤ 1) ∧
      ∃ C : Matrix (Fin s) (Fin s) L, u ^ κ.aux_sym_931 s * κ.auxDef_116 z ⟨s, by omega⟩ * C.det = 1 ∧ ∀ a,
          ∃ ρ : L,
        w (u * ρ) ≤ 1 ∧ (aux_sym_6518.kind ≠ 1 → ρ = 0) ∧ ∀ l, w (∑ b, C a b * z.V l b - ρ * aux_sym_6518.e l) ≤ 1 := by
  classical
  obtain ⟨τ, ne, hτ⟩ := aux_sym_2194 L _ w _ (of fun l c => aux_sym_6518.auxDef_226 u l * aux_sym_6518.aux_sym_4531 z l c) aux_sym_6518.τ (by
    rw [AuxStruct121.aux_eq_lem_1193]
    exact mul_ne_zero (zpow_ne_zero _ u0) (w.ne_zero_iff.1 (left_ne_zero_of_mul_eq_one
      (aux_sym_6518.prod_eq_lem_142 z w ε (fun h => (hk h).1) hV))))
  refine ⟨τ, ?_⟩
  intro κ
  change ∀ i, lead (of fun l c => κ.auxDef_226 u l * κ.aux_sym_4531 z l c) κ.τ i ≠ 0 at ne
  have p0 : ∀ i, κ.auxDef_116 z i ≠ 0 := fun i =>
      right_ne_zero_of_mul ((κ.aux_eq_lem_1193 z u i).symm.trans_ne (ne i))
  have aux_sym_10745 : ∀ (i : Fin (s + r)) l, w (u ^ κ.aux_sym_931 i * κ.auxDef_226 u l * aux_sym_14 (κ.aux_sym_4531 z) κ.τ i l /
      (u ^ κ.aux_sym_931 (i + 1) * κ.auxDef_116 z i.succ)) ≤ 1 := fun i l => by
    rw [← AuxStruct121.aux_lem_30705, map_div₀]
    exact div_le_one_of_le₀ (((hτ i).1 l).trans_eq (congrArg w (κ.aux_eq_lem_1193 z u i.succ)))
        (w.nonneg _)
  have aux_sym_7014 : w 0 ≤ 1 := by simp
  refine ⟨p0, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j)) <;>
      simp only [AuxStruct121.aux_sym_201, zpow_zero, zpow_one, mul_one, div_self (one_ne_zero' L), one_mul,
          zero_div]
    · exact hu
    · exact (hx l).1
    · exact (hx l).2
    · exact aux_sym_7014
    · split_ifs with h
      · have := aux_sym_10745 (j.natAdd s) κ.i₀
        by_cases h' : (κ.τ.symm κ.i₀ : ℕ) < s + j
        · obtain ⟨c, c₁, c₂, c₃⟩ := sum_eq_zero_lem_26 (κ.aux_sym_4531 z) κ.τ (j.natAdd s) (p0 _)
          have := c₃ _ h'
          rw [Equiv.apply_symm_apply] at this
          rwa [aux_sym_4906 _ _ _ c₁ c₂ c₃, this, mul_zero, zero_div, zero_mul]
        · rw [show κ.aux_sym_931 (j.natAdd s) = 0 from if_neg fun e => h' e.2, show κ.auxDef_226 u κ.i₀ =
              u from if_pos ⟨h, rfl⟩] at this
          refine (congrArg w ?_).trans_le this
          rw [zpow_sub₀ u0, zpow_one, zpow_zero, one_mul, div_mul_div_comm, mul_comm,
              mul_comm (κ.auxDef_116 _ _)]
          rfl
      · rwa [zero_div, zero_mul]
    · obtain ⟨c, c₁, c₂⟩ := κ.aux_lem_14067 z hB a
      rw [c₂, mul_div_assoc, mul_div_cancel_left₀ _ (show κ.aux_sym_363 z ≠ 0 from hB), mul_assoc, map_mul,
          mul_comm _ lam]
      refine mul_le_one₀ ?_ (w.nonneg _) (hν a c c₁ l)
      split_ifs with h
      exacts [(hk h).1.le, (map_one w).le]
    · split_ifs with h
      · rwa [zero_div, zero_mul]
      · refine (congrArg w ?_).trans_le (aux_sym_10745 (j.natAdd s) l)
        rw [show κ.auxDef_226 u l = 1 from if_neg h, zpow_sub₀ u0, mul_one, div_mul_div_comm,
            mul_comm, mul_comm (κ.auxDef_116 _ _)]
        rfl
    · exact hl
    · obtain ⟨h₁, h₂⟩ := (hτ (j.natAdd s)).2 1 fun l => by
        simp only [of_apply, AuxStruct121.auxDef_226, AuxStruct121.aux_sym_4531, Fin.append_right]
        by_cases h : aux_sym_6518.kind = 1
        · have h₃ := (hk h).2 l
          by_cases e : l = aux_sym_6518.i₀ <;> by_cases e₁ : l = .inr j <;> by_cases e₂ : aux_sym_6518.i₀ =
              .inr j <;> simp_all
        · by_cases e₁ : l = .inr j <;> simp [h, e₁]
      erw [κ.aux_eq_lem_1193, κ.aux_eq_lem_1193] at h₁ h₂
      rw [zpow_sub₀ u0, div_mul_div_comm, mul_comm, mul_assoc, mul_comm (κ.auxDef_116 _ _), map_div₀]
      refine div_le_one_of_le₀ ?_ (w.nonneg _)
      rw [map_mul w (ite _ _ _)]
      split_ifs at hw ⊢
      · rwa [map_pow, hw, ← mul_one (2 ^ _ : ℝ)]
      · rw [map_one]
        exact h₂ hw
  · choose c c₁ c₂ c₃ using fun a : Fin s => sum_eq_zero_lem_26 _ κ.τ (a.castAdd r) (ne _)
    obtain ⟨P, hP⟩ : ∃ P, P = lead (of fun l c => κ.auxDef_226 u l * κ.aux_sym_4531 z l c) κ.τ := ⟨_, rfl⟩
    have hm := fun a => aux_sym_4906 _ _ _ (c₁ a) (c₂ a) (c₃ a)
    have le : ∀ i l, w (aux_sym_14 (of fun l c => κ.auxDef_226 u l * κ.aux_sym_4531 z l c) κ.τ i l / P i.succ) ≤
        1 := fun i l => by
      rw [map_div₀, hP]
      exact div_le_one_of_le₀ ((hτ i).1 l) (w.nonneg _)
    rw [← hP] at ne hm
    refine ⟨of fun a b => P (a.castAdd r).castSucc / P (a.castAdd r).succ * c a (b.castAdd r), ?_,
        fun a => ?_⟩
    · have := telescope (fun a : Fin (s + 1) => (P ⟨a, by omega⟩)⁻¹)
        (fun a => P (a.castAdd r).castSucc / P (a.castAdd r).succ) fun a => by
          rw [div_eq_mul_inv]
          exact inv_mul_cancel_left₀ (ne _) _
      rw [show P ⟨(0 : Fin (s + 1)), _⟩ = 1 from hP ▸ det_fin_zero, inv_one, one_mul] at this
      rw [det_of_lowerTriangular _ fun a b
          h => by rw [of_apply, c₂ a _ h, mul_zero], ← κ.aux_eq_lem_1193 z u ⟨s, by omega⟩, ← hP]
      simp only [of_apply, c₁, mul_one, this]
      exact mul_inv_cancel₀ (ne _)
    · obtain ⟨Y, hY⟩ : ∃ Y : σ ⊕ Fin r → L, ∀ l, ∑ b,
          P (a.castAdd r).castSucc / P (a.castAdd r).succ * c a (b.castAdd r) *
        z.V l b = Y l := ⟨_, fun _ => rfl⟩
      have key : ∀ l, w (aux_sym_6518.auxDef_226 u l * if aux_sym_6518.kind = 1 ∧
          l ≠ aux_sym_6518.i₀ then aux_sym_6518.e aux_sym_6518.i₀ * Y l - aux_sym_6518.e l * Y aux_sym_6518.i₀ else Y l) ≤ 1 := by
        refine fun l => (congrArg w ?_).trans_le (le (a.castAdd r) l)
        rw [hm, Fin.sum_univ_add, Finset.sum_eq_zero (f := fun j : Fin r => _) fun j _ => by
          rw [c₂ a _ (a.2.trans_le (Nat.le_add_right _ _)), mul_zero], add_zero]
        simp only [← hY, of_apply, AuxStruct121.aux_sym_4531, Fin.append_left, Finset.mul_sum, Finset.sum_div, κ,
            AuxStruct121.auxDef_226]
        by_cases h : aux_sym_6518.kind = 1 ∧ l ≠ aux_sym_6518.i₀ <;>
            simp only [h, if_true, if_false, ← Finset.sum_sub_distrib, Finset.mul_sum,
          ne_eq, not_false_eq_true, and_self] <;> exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [of_apply, hY]
      by_cases h : aux_sym_6518.kind = 1
      · have e0 : (aux_sym_6518.e aux_sym_6518.i₀ : L) ≠ 0 := w.ne_zero_iff.1 ((hk h).1.trans_ne one_ne_zero)
        refine ⟨Y aux_sym_6518.i₀ / aux_sym_6518.e aux_sym_6518.i₀, ?_, fun h' => absurd h h', fun l => ?_⟩
        · simpa [AuxStruct121.auxDef_226, h, (hk h).1] using key aux_sym_6518.i₀
        · by_cases e : l = aux_sym_6518.i₀
          · rwa [e, div_mul_cancel₀ _ e0, sub_self]
          · have := key l
            rw [AuxStruct121.auxDef_226, if_neg fun h => e h.2, if_pos ⟨h, e⟩, one_mul] at this
            rwa [show Y l - Y aux_sym_6518.i₀ / aux_sym_6518.e aux_sym_6518.i₀ * aux_sym_6518.e l =
                (aux_sym_6518.e aux_sym_6518.i₀ * Y l - aux_sym_6518.e l * Y aux_sym_6518.i₀) / aux_sym_6518.e aux_sym_6518.i₀ by field_simp,
              map_div₀, (hk h).1, div_one]
      · exact ⟨0, by simp, fun _ => rfl, fun l => by simpa [AuxStruct121.auxDef_226, h] using key l⟩

end aux_sym_5167.One

end

end

section

noncomputable section
namespace aux_sym_5167.One
open MvPolynomial NumberField aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037

theorem aux_le_lem_6883 {r K k l y : ℕ} (hr : 0 < r) (hK : r ≤ K) (hk : 0 < k)
    (hl : 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l) :
    ∃ l', l' + (r - 1) * (l + 10 * K + 10 + 1) = r * (l - y - 4) ∧ l' ≤ l + 10 * K + 10 ∧
      2 * k * (K * (l + 10 * K + 10 - l') + 4 * (K + 1) ^ 2) ≤ l' ∧ 10 * K + 10 ≤ l := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨T, hT⟩ : ∃ T, T = (K + 1) * (y + K + 1) := ⟨_, rfl⟩
  have h₁ : r * (y + 10 * K + 15) + (y + 10 * K + 15) ≤ 15 * T :=
    (Nat.succ_mul _ _).ge.trans ((Nat.mul_le_mul (by omega : _ ≤ K + 1)
        (by omega : _ ≤ 15 * (y + K + 1))).trans_eq
      (by rw [hT]; ring))
  have h₂ : 100 * (k * ((K + 1) * T)) ≤ l := le_of_eq_of_le (by rw [hT]; ring) hl
  have h₃ : T ≤ k * ((K + 1) * T) := (Nat.le_mul_of_pos_left _ K.succ_pos).trans
      (Nat.le_mul_of_pos_left _ hk)
  have h₄ : (K + 1) ^ 2 ≤ (K + 1) * T := by
    rw [sq, hT]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (by omega : r * (y + 10 * K + 15) + (y + 4) ≤ l)
  refine ⟨t, ?_, by omega, ?_, by omega⟩
  · rw [show r * (y + 10 * K + 15) + (y + 4) + t - y - 4 =
        r * (y + 10 * K + 15) + t by omega, Nat.succ_sub_one,
      Nat.succ_eq_add_one]
    ring
  · have h₅ : K * (r * (y + 10 * K + 15) + (y + 4) + t + 10 * K + 10 - t) ≤ (K + 1) * (15 * T) :=
      Nat.mul_le_mul K.le_succ (by omega)
    refine (Nat.mul_le_mul_left _ (by linarith : _ ≤ 19 * ((K + 1) * T))).trans ?_
    linarith

end aux_sym_5167.One

end

end
