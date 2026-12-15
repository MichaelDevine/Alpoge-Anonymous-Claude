module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticNs3072

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

namespace CoreArithmeticNs2924

private theorem core_arithmetic_eq_lem_9622 {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec (fun x => f x + g x) :=
  Primrec.nat_add.comp hf hg

private theorem core_arithmetic_eq_lem_13948 {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec (fun x => f x * g x) :=
  Primrec.nat_mul.comp hf hg

private theorem core_arithmetic_eq_lem_3804 {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun x => f x ^ 3) :=
  (core_arithmetic_eq_lem_13948 (core_arithmetic_eq_lem_13948 hf hf) hf).of_eq fun x => by ring

private theorem core_arithmetic_eq_lem_15080 {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun x => f x ^ 2) :=
  (core_arithmetic_eq_lem_13948 hf hf).of_eq fun x => by ring

private theorem core_arithmetic_eq_lem_22230 {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun x => f x + 1) :=
  core_arithmetic_eq_lem_9622 hf (Primrec.const 1)

end CoreArithmeticNs2924

open CoreArithmeticNs2924 in
theorem core_arithmetic_eq_lem_20858 : CoreArithmeticNs2924 := by
  refine ⟨?_, ?_⟩
  · have h_eq_hyp_6100 : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
    have h_mem_hyp_2252 : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
    exact core_arithmetic_eq_lem_9622 (core_arithmetic_eq_lem_22230 h_mem_hyp_2252)
      (core_arithmetic_eq_lem_13948 (Primrec.const 2400)
        (core_arithmetic_eq_lem_15080 (core_arithmetic_eq_lem_13948 (core_arithmetic_eq_lem_22230 h_eq_hyp_6100) (core_arithmetic_eq_lem_3804 h_mem_hyp_2252))))
  · have h_eq_hyp_6100 : Primrec (fun p : ℕ × ℕ × ℕ => p.1) := Primrec.fst
    have hbase : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
    have hshift : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
    exact core_arithmetic_eq_lem_9622 hshift
      (core_arithmetic_eq_lem_13948 (Primrec.const 2)
        (core_arithmetic_eq_lem_13948 (core_arithmetic_eq_lem_13948 (core_arithmetic_eq_lem_22230 h_eq_hyp_6100) (core_arithmetic_eq_lem_3804 hshift))
          (core_arithmetic_eq_lem_15080 hbase)))

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
